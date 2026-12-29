import Mathlib

/-! The biquaternion division criterion for a six-dimensional Albert form. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.kaplansky_conjecture.lean#L2693-L3203 (via LTS Wiki)
namespace Kap15
namespace KaplanskyCorner
open Matrix

/-- Two noncommuting entries give a noncommutative rank-one corner whenever a
second row is available. -/
theorem corner_of_entries {D n : Type*} [Ring D] [Nontrivial D] [Fintype n] [DecidableEq n]
    (i j : n) (ne : i ≠ j) (x y : D) (nc : x*y ≠ y*x) :
    ∃ e a b : Matrix n n D, e*e=e ∧ e≠0 ∧ e≠1 ∧ e*a*e=a ∧ e*b*e=b ∧ a*b≠b*a := by
  refine ⟨single i i 1,single i i x,single i i y,by simp,?_,?_,by simp,by simp,?_⟩
  · intro eq
    have := congrArg (fun m : Matrix n n D => m i i) eq
    simp at this
  · intro eq
    have := congrArg (fun m : Matrix n n D => m j j) eq
    simp [single,ne] at this
  · intro eq
    apply nc
    have := congrArg (fun m : Matrix n n D => m i i) eq
    simpa using this

/-- Three matrix indices give two noncommuting matrix units in the corner
supported on the first two indices. -/
theorem corner_of_three {D n : Type*} [Ring D] [Nontrivial D] [Fintype n] [DecidableEq n]
    (i j k : n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ e a b : Matrix n n D, e*e=e ∧ e≠0 ∧ e≠1 ∧ e*a*e=a ∧ e*b*e=b ∧ a*b≠b*a := by
  let e : Matrix n n D := single i i 1 + single j j 1
  let a : Matrix n n D := single i i 1
  let b : Matrix n n D := single i j 1
  have right (c : D) : single i i c * (single j j 1 : Matrix n n D) = 0 :=
    single_mul_single_of_ne _ _ _ _ ij _
  have left (c : D) : single j j (1 : D) * single i i c = 0 :=
    single_mul_single_of_ne _ _ _ _ ij.symm _
  refine ⟨e,a,b,?_,?_,?_,?_,?_,?_⟩
  · simp [e,add_mul,mul_add,left,right]
  · intro eq
    have := congrArg (fun m : Matrix n n D => m i i) eq
    simp [e,single,ij.symm] at this
  · intro eq
    have := congrArg (fun m : Matrix n n D => m k k) eq
    simp [e,single,ik,jk] at this
  · simp [e,a,add_mul,mul_add,left,right]
  · simp [e,b,add_mul,mul_add,single_mul_single_of_ne _ _ _ _ ij.symm]
  · intro eq
    have ab : a * b = b := by simp [a,b]
    have ba : b * a = 0 := single_mul_single_of_ne _ _ _ _ ij.symm _
    rw [ab,ba] at eq
    have := congrArg (fun m : Matrix n n D => m i j) eq
    simp [b] at this

end KaplanskyCorner

namespace KaplanskyCorner
open Matrix

/-- A sixteen-dimensional central simple algebra with zero divisors has a
proper nonzero idempotent with noncommutative corner. -/
theorem noncommutative_corner {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A]
    (dim : Module.finrank F A = 16) (bad : ¬ NoZeroDivisors A) :
    ∃ e a b : A, e*e=e ∧ e≠0 ∧ e≠1 ∧ e*a*e=a ∧ e*b*e=b ∧ a*b≠b*a := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower F inferInstance
  obtain ⟨n,hn,D,div,alg,finite,⟨φ⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  have two : 2 ≤ n := by
    have hp := NeZero.pos n
    by_contra h
    have eq : n = 1 := by omega
    subst n
    let f := φ.toRingEquiv.trans (Matrix.uniqueRingEquiv : Matrix (Fin 1) (Fin 1) D ≃+* D)
    exact bad (f.injective.noZeroDivisors f (map_zero f) (map_mul f))
  have result : ∃ e a b : Matrix (Fin n) (Fin n) D, e*e=e ∧ e≠0 ∧ e≠1 ∧ e*a*e=a ∧ e*b*e=b ∧ a*b≠b*a := by
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have ij : i ≠ j := by intro h; exact Nat.zero_ne_one (Fin.mk.inj h)
    by_cases large : 3 ≤ n
    · let k : Fin n := ⟨2,by omega⟩
      exact corner_of_three i j k ij (by intro h; have := Fin.mk.inj h; omega)
        (by intro h; have := Fin.mk.inj h; omega)
    · by_cases nc : ∃ x y : D, x*y ≠ y*x
      · obtain ⟨x,y,h⟩ := nc
        exact corner_of_entries i j ij x y h
      · push Not at nc
        have : Algebra.IsCentral F (Matrix (Fin n) (Fin n) D) := Algebra.IsCentral.of_algEquiv F _ _ φ
        have onto (x : D) : ∃ r : F, algebraMap F D r = x := by
          have xc : x ∈ Subalgebra.center F D := Subalgebra.mem_center_iff.mpr (fun y => nc y x)
          have mx : scalarAlgHom (Fin n) F x ∈ Subalgebra.center F (Matrix (Fin n) (Fin n) D) := by
            rw [subalgebraCenter_eq_scalarAlgHom_map]
            exact ⟨x,xc,rfl⟩
          obtain ⟨r,hr⟩ := (Algebra.IsCentral.mem_center_iff F).mp mx
          refine ⟨r,?_⟩
          simpa [algebraMap_matrix_apply] using (congrArg (fun m : Matrix (Fin n) (Fin n) D => m i i) hr).symm
        have d1 := (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := F) (E := D)).mpr
          ⟨(algebraMap F D).injective,onto⟩
        have size := φ.toLinearEquiv.finrank_eq
        rw [dim,Module.finrank_matrix,Fintype.card_fin,d1,show n=2 by omega] at size
        exact False.elim ((by decide : ¬16=2*2*1) size)
  obtain ⟨e,a,b,he,e0,e1,ha,hb,nc⟩ := result
  refine ⟨φ.symm e,φ.symm a,φ.symm b,?_,?_,?_,?_,?_,?_⟩
  · rw [←map_mul,he]
  · simpa using e0
  · simpa using e1
  · rw [←map_mul,←map_mul,ha]
  · rw [←map_mul,←map_mul,hb]
  · rw [←map_mul,←map_mul]
    exact φ.symm.injective.ne nc

end KaplanskyCorner

section

namespace KaplanskyCentral
open QuaternionAlgebra

/-- Conjugating by the four quaternion basis units and averaging gives
the real part, whose four translates read off every coordinate. -/
theorem quaternion_averaging {K : Type*} [Field K] [NeZero (2:K)] (a b : K) (ha : a≠0) (hb : b≠0) :
    let Q := QuaternionAlgebra K a 0 b
    ∃ π : Q →ₗ[K] K, ∃ l r h w : Fin 4 → Q,
      π 1 = 1 ∧
      (∀ x, ∑ i,l i*x*r i=algebraMap K Q (π x)) ∧
      (∀ x, ∑ i,π (h i*x) • w i=x) := by
  intro Q
  let e : Fin 4 → Q := ![⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
  let d : Fin 4 → Q := ![⟨1,0,0,0⟩,⟨0,a⁻¹,0,0⟩,⟨0,0,b⁻¹,0⟩,⟨0,0,0,-(a*b)⁻¹⟩]
  let π : Q →ₗ[K] K := reₗ a 0 b
  have two : (2:K) ≠ 0 := NeZero.ne _
  have four : (4:K) ≠ 0 := by convert mul_ne_zero two two using 1; ring
  refine ⟨π,fun i=>(4:K)⁻¹ • e i,d,d,e,rfl,?_,?_⟩
  · intro x
    rcases x with ⟨x₀,x₁,x₂,x₃⟩
    ext <;> simp [Q,Fin.sum_univ_succ,e,d,π,reₗ,QuaternionAlgebra.algebraMap_eq,smul_eq_mul]
      <;> field_simp <;> ring
  · intro x
    rcases x with ⟨x₀,x₁,x₂,x₃⟩
    ext <;> simp [Q,Fin.sum_univ_succ,e,d,π,reₗ,re_mul,smul_eq_mul]
      <;> field_simp

end KaplanskyCentral

end

section

namespace KaplanskyCentral

theorem simple_of_averaging {K A ι : Type*} [Field K] [Ring A] [Algebra K A] [Fintype ι]
    (π : A →ₗ[K] K) (l r h w : ι → A) (one : π 1 = 1)
    (avg : ∀x,∑i,l i*x*r i=algebraMap K A (π x)) (recover : ∀x,∑i, π (h i*x) • w i=x) :
    IsSimpleRing A ∧ Algebra.IsCentral K A := by
  classical
  have : Nontrivial A := nontrivial_of_ne 0 1 (fun h => zero_ne_one ((map_zero π).symm.trans ((congrArg π h).trans one)))
  constructor
  · apply isSimpleRing_iff_isTwoSided_imp.mpr
    refine ⟨inferInstance,?_⟩
    intro I two
    by_cases bot : I=⊥
    · exact Or.inl bot
    right
    obtain ⟨x,hx,x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
    have somei : ∃ i,π (h i*x) ≠ 0 := by
      by_contra! zero
      exact x0 (by simpa [zero] using (recover x).symm)
    obtain ⟨i,hi⟩ := somei
    apply I.eq_top_of_isUnit_mem (x:=algebraMap K A (π (h i*x))) _ ((isUnit_iff_ne_zero.mpr hi).map _)
    rw [←avg]
    exact I.sum_mem fun z _ => I.mul_mem_right _ (I.mul_mem_left _ (I.mul_mem_left _ hx))
  · constructor
    intro x hx
    refine ⟨π x,?_⟩
    have comm := Subalgebra.mem_center_iff.mp hx
    have base : ∑ i, l i * r i=1 := by simpa [one] using avg 1
    change algebraMap K A (π x)=x
    rw [←avg]
    calc
      _ = ∑ i,x*(l i*r i) := Finset.sum_congr rfl fun i _ => by rw [comm (l i),mul_assoc]
      _ = x := by rw [←Finset.mul_sum,base,mul_one]

end KaplanskyCentral

end

section

namespace KaplanskyCentral
open scoped TensorProduct
open TensorProduct

theorem tensor_averaging {K A B ι κ : Type*} [Field K] [Ring A] [Algebra K A]
    [Ring B] [Algebra K B] [Fintype ι] [Fintype κ]
    (π : A →ₗ[K] K) (l r h w : ι → A) (one : π 1 = 1)
    (avg : ∀x,∑i,l i*x*r i=algebraMap K A (π x)) (recover : ∀x,∑i,π (h i*x) • w i=x)
    (ρ : B →ₗ[K] K) (L R H W : κ → B) (one' : ρ 1 = 1)
    (avg' : ∀x,∑i,L i*x*R i=algebraMap K B (ρ x)) (recover' : ∀x,∑i,ρ (H i*x) • W i=x) :
    let T := A ⊗[K] B
    ∃ τ : T →ₗ[K] K, ∃ l' r' h' w' : ι × κ → T,
      τ 1 = 1 ∧ (∀ x,∑ i,l' i*x*r' i=algebraMap K T (τ x)) ∧
      (∀ x,∑ i,τ (h' i*x) • w' i=x) := by
  classical
  intro T
  let τ : T →ₗ[K] K := (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map π ρ)
  have tm (x : A) (y : B) : τ (x ⊗ₜ[K] y)=π x*ρ y := rfl
  let tensor (f : ι→A) (g : κ→B) (i : ι×κ) : T := f i.1 ⊗ₜ[K] g i.2
  refine ⟨τ,tensor l L,tensor r R,tensor h H,tensor w W,?_,?_,?_⟩
  · rw [Algebra.TensorProduct.one_def,tm,one,one',one_mul]
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [mul_add,add_mul,Finset.sum_add_distrib,hx,hy]
    | tmul x y =>
      simp only [T,tensor,Fintype.sum_prod_type,Algebra.TensorProduct.tmul_mul_tmul,tm]
      simp_rw [←TensorProduct.tmul_sum,avg',←TensorProduct.sum_tmul,avg]
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul_smul,←Algebra.TensorProduct.one_def,Algebra.algebraMap_eq_smul_one]
  · intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [mul_add,add_smul,Finset.sum_add_distrib,hx,hy]
    | tmul x y =>
      simp only [T,tensor,Fintype.sum_prod_type,Algebra.TensorProduct.tmul_mul_tmul,tm]
      simp_rw [←TensorProduct.smul_tmul_smul,←TensorProduct.tmul_sum,recover',←TensorProduct.sum_tmul,recover]

end KaplanskyCentral

end

section

namespace KaplanskyCentral
open scoped TensorProduct

theorem quaternion_central_simple {K : Type*} [Field K] [NeZero (2:K)] (a b : K)
    (ha : a≠0) (hb : b≠0) : let Q := QuaternionAlgebra K a 0 b
    IsSimpleRing Q ∧ Algebra.IsCentral K Q := by
  obtain ⟨π,l,r,h,w,one,avg,rec⟩ := quaternion_averaging a b ha hb
  exact simple_of_averaging π l r h w one avg rec

/-- The tensor product of the two symbol quaternions is central simple,
including when either symbol quaternion splits. -/
theorem biquaternion_central_simple {K : Type*} [Field K] [NeZero (2:K)] (a b c d : K)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0) :
    let A := QuaternionAlgebra K a 0 b ⊗[K] QuaternionAlgebra K c 0 d
    IsSimpleRing A ∧ Algebra.IsCentral K A := by
  obtain ⟨π,l,r,h,w,one,avg,rec⟩ := quaternion_averaging a b ha hb
  obtain ⟨ρ,L,R,H,W,one',avg',rec'⟩ := quaternion_averaging c d hc hd
  obtain ⟨τ,l',r',h',w',onet,avgt,rect⟩ := tensor_averaging π l r h w one avg rec
    ρ L R H W one' avg' rec'
  exact simple_of_averaging τ l' r' h' w' onet avgt rect

end KaplanskyCentral

end

open scoped TensorProduct
namespace KaplanskyAlbert

theorem pure_pair_isUnit {F : Type*} [Field F] (a b c d : F)
    (anis : ∀ v : Fin 6 → F, a*v 0^2 + b*v 1^2 - a*b*v 2^2 - c*v 3^2 - d*v 4^2 + c*d*v 5^2 = 0 → v=0)
    (u : QuaternionAlgebra F a 0 b) (v : QuaternionAlgebra F c 0 d) (hu : u.re = 0) (hv : v.re = 0)
    (nonzero : u ⊗ₜ[F] (1 : QuaternionAlgebra F c 0 d) +
      (1 : QuaternionAlgebra F a 0 b) ⊗ₜ[F] v ≠ 0) :
    IsUnit (u ⊗ₜ[F] (1 : QuaternionAlgebra F c 0 d) + (1 : QuaternionAlgebra F a 0 b) ⊗ₜ[F] v) := by
  let U := QuaternionAlgebra F a 0 b
  let V := QuaternionAlgebra F c 0 d
  let s := a*u.imI^2 + b*u.imJ^2 - a*b*u.imK^2
  let t := c*v.imI^2 + d*v.imJ^2 - c*d*v.imK^2
  have ns : s - t ≠ 0 := by
    intro h
    let w : Fin 6 → F := ![u.imI,u.imJ,u.imK,v.imI,v.imJ,v.imK]
    have hw : w=0 := anis w (by
      change s - c*v.imI^2 - d*v.imJ^2 + c*d*v.imK^2=0
      dsimp [t] at h
      linear_combination h)
    have u0 : u=0 := by
      apply QuaternionAlgebra.ext hu
      · exact congrFun hw 0
      · exact congrFun hw 1
      · exact congrFun hw 2
    have v0 : v=0 := by
      apply QuaternionAlgebra.ext hv
      · exact congrFun hw 3
      · exact congrFun hw 4
      · exact congrFun hw 5
    exact nonzero (by rw [u0,v0]; simp)
  have us : u*u = algebraMap F U s := by ext <;> simp [U,s,hu,QuaternionAlgebra.algebraMap_eq] <;> ring
  have vt : v*v = algebraMap F V t := by ext <;> simp [V,t,hv,QuaternionAlgebra.algebraMap_eq] <;> ring
  let l := u ⊗ₜ[F] (1 : V)
  let r := (1 : U) ⊗ₜ[F] v
  have commute : Commute l r := by simp [Commute,SemiconjBy,l,r,Algebra.TensorProduct.tmul_mul_tmul]
  have pm : Commute (l+r) (l-r) := (Commute.refl l).add_left commute.symm |>.sub_right (commute.add_left (Commute.refl r))
  have prod : (l+r)*(l-r) = algebraMap F (U ⊗[F] V) (s-t) := by
    rw [add_mul,mul_sub,mul_sub,commute.symm.eq]
    have h : (l*l-l*r)+(l*r-r*r) = l*l-r*r := by abel
    rw [h,map_sub]
    congr 1
    · simp only [l,Algebra.TensorProduct.tmul_mul_tmul, mul_one,us,Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul,TensorProduct.tmul_smul]
      rfl
    · simp only [r,Algebra.TensorProduct.tmul_mul_tmul, mul_one,vt,Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul]
      rfl
  exact (pm.isUnit_mul_iff.mp (prod ▸ (isUnit_iff_ne_zero.mpr ns).map (algebraMap F (U ⊗[F] V)))).1

set_option maxHeartbeats 1200000 in
theorem skew_involution {F : Type*} [Field F] [NeZero (2 : F)] (a b c d : F)
    (anis : ∀ v : Fin 6 → F, a*v 0^2 + b*v 1^2 - a*b*v 2^2 - c*v 3^2 - d*v 4^2 + c*d*v 5^2 = 0 → v=0) :
    let D := QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F c 0 d
    ∃ γ : D → D, Function.Involutive γ ∧ (∀ x y, γ (x*y)=γ y*γ x) ∧ (∀ x y, γ (x-y)=γ x-γ y) ∧
      γ 0=0 ∧ ∀ w : D, γ w = -w → w ≠ 0 → IsUnit w := by
  let conjugation (u v : F) : QuaternionAlgebra F u 0 v →ₗ[F] QuaternionAlgebra F u 0 v :=
    { toFun := star, map_add' := star_add, map_smul' := QuaternionAlgebra.star_smul' }

  let conjugate : (QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F c 0 d) →ₗ[F]
      (QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F c 0 d) :=
    TensorProduct.map (conjugation a b) (conjugation c d)

  have conjugate_tmul (u : QuaternionAlgebra F a 0 b) (v : QuaternionAlgebra F c 0 d) :
      conjugate (u ⊗ₜ[F] v) = star u ⊗ₜ[F] star v := rfl

  have conjugate_involutive : Function.Involutive (conjugate) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [conjugate_tmul]
    | add x y hx hy => simp [hx,hy]

  have conjugate_mul (x y : QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F c 0 d) :
      conjugate (x*y) = conjugate y * conjugate x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp [add_mul, mul_add, hx,hz]
    | tmul u v =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x z hx hz => simp [add_mul,mul_add,hx,hz]
      | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul,conjugate_tmul]

  have skew_normal
      (x : QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F c 0 d)
      (hx : conjugate x = -x) :
      ∃ (u : QuaternionAlgebra F a 0 b) (v : QuaternionAlgebra F c 0 d),
        u.re=0 ∧ v.re=0 ∧ x = u ⊗ₜ[F] 1 + 1 ⊗ₜ[F] v := by
    let B := (QuaternionAlgebra.basisOneIJK a 0 b).tensorProduct (QuaternionAlgebra.basisOneIJK c 0 d)
    have invariant (i j : Fin 4) (same : (i=0 ↔ j=0)) (z : QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F c 0 d) :
        B.repr (conjugate z) (i,j) = B.repr z (i,j) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simpa using congrArg₂ (·+·) hx hy
      | tmul u v =>
        rw [conjugate_tmul]
        simp only [B,Module.Basis.tensorProduct_repr_tmul_apply,QuaternionAlgebra.coe_basisOneIJK_repr]
        fin_cases i <;> fin_cases j <;> simp at same ⊢
    have vanish (i j : Fin 4) (same : (i=0 ↔ j=0)) : B.repr x (i,j)=0 := by
      have h := invariant i j same x
      rw [hx,map_neg] at h
      change -B.repr x (i,j) = B.repr x (i,j) at h
      have h2 : 2 * B.repr x (i,j) = 0 := by
        rw [two_mul]
        exact (congrArg (· + B.repr x (i,j)) h).symm.trans (neg_add_cancel _)
      exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)
    let u : QuaternionAlgebra F a 0 b := ⟨0,B.repr x (1,0),B.repr x (2,0),B.repr x (3,0)⟩
    let v : QuaternionAlgebra F c 0 d := ⟨0,B.repr x (0,1),B.repr x (0,2),B.repr x (0,3)⟩
    refine ⟨u,v,rfl,rfl,B.repr.injective ?_⟩
    ext ⟨i,j⟩
    simp only [map_add,Finsupp.coe_add,Pi.add_apply]
    change B.repr x (i,j) = _ + _
    simp only [B,Module.Basis.tensorProduct_repr_tmul_apply,QuaternionAlgebra.coe_basisOneIJK_repr]
    fin_cases i <;> fin_cases j <;> simp [u,v]
    all_goals try (apply vanish; decide)
    all_goals rfl
  refine ⟨conjugate,conjugate_involutive,conjugate_mul,map_sub _,map_zero _,?_⟩
  intro w skew nz
  obtain ⟨u,v,hu,hv,eq⟩ := skew_normal w skew
  rw [eq] at nz ⊢
  exact pure_pair_isUnit a b c d anis u v hu hv nz

end KaplanskyAlbert

namespace Kaplansky

/-- A nonzero element generates a simple ring as a two-sided ideal. -/
theorem simple_sandwich {A : Type*} [Ring A] [IsSimpleRing A] {x y : A} (hy : y ≠ 0)
    (kill : ∀ t : A, x*t*y = 0) : x = 0 := by
  let S : Set A := {z | ∀ t : A, x*t*z=0}
  let I := TwoSidedIdeal.mk' S (by intro t; exact mul_zero _)
    (by intro a b ha hb t; rw [mul_add,ha t,hb t,add_zero])
    (by intro a ha t; rw [mul_neg,ha t,neg_zero])
    (by intro a b hb t; simpa only [mul_assoc] using hb (t*a))
    (by intro a b ha t; rw [← mul_assoc,ha t,zero_mul])
  have one : (1 : A) ∈ I := IsSimpleRing.one_mem_of_ne_zero_mem I hy
    (by simpa only [I,TwoSidedIdeal.mem_mk',S,Set.mem_ofPred_eq] using kill)
  have all : ∀ t : A, x*t*1=0 := by simpa only [I,TwoSidedIdeal.mem_mk',S,Set.mem_ofPred_eq] using one
  simpa using all 1

/-- A proper matrix corner that is noncommutative forces a nonzero skew nonunit
under any ring involution. -/
theorem skew_nonunit_of_corner {A : Type*} [Ring A] [IsSimpleRing A]
    (γ : A → A) (invol : Function.Involutive γ) (rev : ∀ x y, γ (x*y) = γ y * γ x)
    (sub : ∀ x y, γ (x-y) = γ x - γ y) (zero : γ 0=0)
    {e a b : A} (ee : e*e=e) (e0 : e≠0) (e1 : e≠1)
    (ha : e*a*e=a) (hb : e*b*e=b) (noncomm : a*b≠b*a) :
    ∃ w : A, γ w = -w ∧ w≠0 ∧ ¬IsUnit w := by
  classical
  by_contra! none
  let Z := fun t : A => e*t*γ e
  have fixedLeft (t : A) : e*Z t=Z t := by simp only [Z, ← mul_assoc,ee]
  have twist (t : A) : γ (Z t)=Z (γ t) := by simp only [Z,rev,invol e, mul_assoc]
  have symm (t : A) : γ (Z t)=Z t := by
    by_contra notsym
    let w := Z t-γ (Z t)
    have skew : γ w = -w := by simp only [w,sub,invol (Z t),neg_sub]
    have wne : w≠0 := sub_ne_zero.mpr (Ne.symm notsym)
    have uw := none w skew wne
    apply e1
    apply uw.mul_right_cancel
    simp only [w,mul_sub,twist,fixedLeft,one_mul]
  have sides {u : A} (hu : e*u*e=u) : e*u=u ∧ u*e=u := by
    constructor
    · calc e*u = e*(e*u*e) := congrArg (e*·) hu.symm
           _ = u := by simpa only [← mul_assoc,ee] using hu
    · calc u*e = (e*u*e)*e := congrArg (·*e) hu.symm
           _ = u := by simpa only [mul_assoc,ee] using hu
  have adj {u : A} (ul : e*u=u) (ur : u*e=u) (t : A) : u*Z t=Z t*γ u := by
    have prod : Z (u*t) = u*Z t := by simp only [Z,← mul_assoc,ul,ur]
    calc u*Z t = γ (u*Z t) := by simpa only [← prod] using (symm (u*t)).symm
         _ = Z t*γ u := by rw [rev,symm]
  obtain ⟨al,ar⟩ := sides ha
  obtain ⟨bl,br⟩ := sides hb
  have commute (t : A) : (a*b)*Z t = (b*a)*Z t := by
    have l : e*(b*a)=b*a := by rw [← mul_assoc,bl]
    have r : b*a*e=b*a := by rw [mul_assoc,ar]
    calc (a*b)*Z t = a*(b*Z t) := mul_assoc ..
         _ = a*(Z t*γ b) := by rw [adj bl br]
         _ = Z t*γ (b*a) := by rw [← mul_assoc,adj al ar,mul_assoc,rev]
         _ = (b*a)*Z t := (adj l r t).symm
  apply noncomm
  apply sub_eq_zero.mp
  apply simple_sandwich (x := a*b-b*a) (y := γ e) (fun h => e0 (invol.injective (h.trans zero.symm)))
  intro t
  have r₁ : a*b*e=a*b := by rw [mul_assoc,br]
  have r₂ : b*a*e=b*a := by rw [mul_assoc,ar]
  have h := commute t
  simp only [Z, ← mul_assoc,r₁,r₂] at h
  simpa only [sub_mul,sub_eq_zero] using h

end Kaplansky

/-- If every nonzero skew element is invertible, a nonsimple-as-division algebra
cannot supply its characteristic noncommuting proper corner. -/
theorem Kaplansky.noZeroDivisors_of_skew_units {A : Type*} [Ring A] [IsSimpleRing A]
    (corner : ¬NoZeroDivisors A → ∃ e a b : A, e*e=e ∧ e≠0 ∧ e≠1 ∧
      e*a*e=a ∧ e*b*e=b ∧ a*b≠b*a)
    (skew : ∃ γ : A → A, Function.Involutive γ ∧ (∀ x y,γ (x*y)=γ y*γ x) ∧
      (∀ x y,γ (x-y)=γ x-γ y) ∧ γ 0=0 ∧ (∀ w, γ w = -w → w≠0 → IsUnit w)) :
    NoZeroDivisors A := by
  classical
  by_contra h
  obtain ⟨e,a,b,ee,h0,h1,ha,hb,hn⟩ := corner h
  obtain ⟨γ,hi,hm,hs,hz,units⟩ := skew
  obtain ⟨w,hw,nw,nu⟩ := Kaplansky.skew_nonunit_of_corner γ hi hm hs hz ee h0 h1 ha hb hn
  exact nu (units w hw nw)

open scoped TensorProduct

namespace Kaplansky

/-- Anisotropy forces each Hilbert symbol parameter to be nonzero. -/
theorem albert_parameters_nonzero {F : Type*} [Field F] {a b c d : F}
    (anis : ∀ v : Fin 6 → F, a*v 0^2 + b*v 1^2 - a*b*v 2^2 -c*v 3^2 -d*v 4^2 + c*d*v 5^2=0 → v=0) :
    a≠0 ∧ b≠0 ∧ c≠0 ∧ d≠0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro ha
    have h := anis ![1,0,0,0,0,0] (by simp [ha])
    simpa using congrFun h 0
  · intro hb
    have h := anis ![0,1,0,0,0,0] (by simp [hb])
    simpa using congrFun h 1
  · intro hc
    have h := anis ![0,0,0,1,0,0] (by simp [hc])
    simpa using congrFun h 3
  · intro hd
    have h := anis ![0,0,0,0,1,0] (by simp [hd])
    simpa using congrFun h 4

/-- The sixteen products of the four distinguished quaternion basis vectors form a basis. -/
theorem biquaternion_finrank (F : Type*) [Field F] (a b c d : F) :
    Module.finrank F (QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F c 0 d) = 16 := by
  let B := (QuaternionAlgebra.basisOneIJK a 0 b).tensorProduct
    (QuaternionAlgebra.basisOneIJK c 0 d)
  rw [Module.finrank_eq_card_basis B]
  decide

end Kaplansky

open scoped TensorProduct

namespace KaplanskyAlbert

/-- Albert's division criterion for a tensor product of two quaternion algebras:
anisotropy of the six-dimensional pure form implies there are no zero divisors. -/
theorem division_of_anisotropic {F : Type*} [Field F] [NeZero (2:F)] (a b c d : F)
    (anis : ∀ v : Fin 6 → F, a*v 0^2 + b*v 1^2 - a*b*v 2^2 - c*v 3^2 - d*v 4^2 + c*d*v 5^2=0 → v=0) :
    NoZeroDivisors (QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F c 0 d) := by
  let A := QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F c 0 d
  obtain ⟨ha,hb,hc,hd⟩ := Kaplansky.albert_parameters_nonzero anis
  obtain ⟨simple, central⟩ := KaplanskyCentral.biquaternion_central_simple a b c d ha hb hc hd
  have dim := Kaplansky.biquaternion_finrank F a b c d
  have finite : FiniteDimensional F A := Module.finite_of_finrank_pos (by rw [show Module.finrank F A=16 from dim]; decide)
  exact Kaplansky.noZeroDivisors_of_skew_units
    (KaplanskyCorner.noncommutative_corner (F := F) dim) (skew_involution a b c d anis)

end KaplanskyAlbert

end Kap15
