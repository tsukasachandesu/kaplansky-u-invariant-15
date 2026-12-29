import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Length

/-! # 商束を一本縮めたときの切断の零点

可換環上で q(z)=0, q(w)=1, B(z,w)=0 とする。商束から w を除いた
切断の零点は z+t w が平面に入る条件であり、t²=0 を満たす。
一次の直交変換で入射条件とこの二重化を分離する。
-/
noncomputable section
open QuadraticMap
namespace H4.Work.T17.Double
set_option maxHeartbeats 550000

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (q : QuadraticForm R M) (z w u : M)

/-- q の極形式に関して歪対称な作用素。 -/
def skew : M →ₗ[R] M :=
  (q.polarBilin u).smulRight w - (q.polarBilin w).smulRight u

theorem orthogonal (v : M) : polar q v (skew q w u v) = 0 := by
  change polar q v (polar q u v • w - polar q w v • u) = 0
  rw [polar_sub_right,polar_smul_right,polar_smul_right,smul_eq_mul,smul_eq_mul,
    polar_comm q v w,polar_comm q v u,mul_comm,sub_self]

def move (t : R) : M →ₗ[R] M := LinearMap.id + t • skew q w u

theorem inverse {t : R} (ht : t ^ 2 = 0) (v : M) :
    move q w u (-t) (move q w u t v) = v := by
  change v + t • skew q w u v + (-t) • skew q w u (v + t • skew q w u v) = v
  rw [map_add,map_smul,neg_smul,smul_add,smul_smul,← _root_.sq,ht,zero_smul,add_zero,
    add_neg_cancel_right]

def motion {t : R} (ht : t ^ 2 = 0) : M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (move q w u t) (move q w u (-t))
    (LinearMap.ext (by intro v; simpa using inverse q w u (t:=-t) (by simpa using ht) v))
    (LinearMap.ext (inverse q w u ht))

theorem preserves {t : R} (ht : t ^ 2 = 0) (v : M) :
    q (motion q w u ht v) = q v := by
  change q (v + t • skew q w u v) = q v
  rw [QuadraticMap.map_add q,q.map_smul,polar_smul_right,orthogonal,← _root_.sq,ht,
    zero_smul,smul_zero,add_zero,add_zero]

theorem axis (hu : polar q u z = 1) (hwz : polar q w z = 0)
    {t : R} (ht : t ^ 2 = 0) : motion q w u ht z = z + t • w := by
  change z + t • (polar q u z • w - polar q w z • u) = _
  rw [hu,hwz,one_smul,zero_smul,sub_zero]

def onPlane (P : Submodule R M) : Prop := ∀ v ∈ P, q v = 0

variable {q z w u} {P : Submodule R M}
theorem square (hP : onPlane q P) (hz : q z = 0) (hw : q w = 1)
    (hwz : polar q w z = 0) {t : R} (h : z + t • w ∈ P) : t ^ 2 = 0 := by
  have e := hP _ h
  rw [QuadraticMap.map_add q,hz,q.map_smul,polar_smul_right,polar_comm q z w,
    hwz,hw,smul_eq_mul,mul_one,smul_zero,zero_add,add_zero,← _root_.sq] at e
  exact e

/-- 平面が直和因子ならば、非被約環の上でも係数は一意。 -/
theorem unique [Invertible (2 : R)] (hP : onPlane q P) (hw : q w = 1)
    (p : M →ₗ[R] M) (im : ∀ v, p v ∈ P) (fix : ∀ v ∈ P, p v = v)
    {s t : R} (hs : z + s • w ∈ P) (ht : z + t • w ∈ P) : s = t := by
  have h : (s-t) • w ∈ P := by
    rw [sub_smul]
    simpa using P.sub_mem hs ht
  have he := fix _ h
  rw [map_smul] at he
  have e := congrArg (fun a => polar q w a) he
  simp only [polar_smul_right,polar_self,hw,two_smul,smul_eq_mul] at e
  have e' := congrArg (fun a => polar q (p w) a) he
  simp only [polar_smul_right,polar_self,hP _ (im w),smul_zero,smul_eq_mul,mul_zero,
    polar_comm q (p w) w] at e'
  apply sub_eq_zero.mp
  apply (isUnit_of_invertible (2 : R)).mul_right_cancel
  rw [zero_mul]
  simpa only [one_add_one_eq_two] using (e'.trans e).symm

theorem incidence_iff (hu : polar q u z = 1) (hwz : polar q w z = 0)
    {t : R} (ht : t ^ 2 = 0) :
    (onPlane q (P.map (motion q w u ht).toLinearMap) ∧
      z + t • w ∈ P.map (motion q w u ht).toLinearMap) ↔
      onPlane q P ∧ z ∈ P := by
  rw [← axis q z w u hu hwz ht,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  refine and_congr_left' ?_
  constructor
  · intro h x hx
    exact (preserves q w u ht x).symm.trans (h _ ⟨x,hx,rfl⟩)
  · rintro h _ ⟨x,hx,rfl⟩
    exact (preserves q w u ht x).trans (h x hx)

/-- t を固定して入射集合から切断の零点に移す。 -/
def fixedParameter (hu : polar q u z = 1) (hwz : polar q w z = 0)
    (t : {r : R // r ^ 2 = 0}) :
    {P : Submodule R M // onPlane q P ∧ z ∈ P} ≃
    {P : Submodule R M // onPlane q P ∧ z + t.val • w ∈ P} :=
  Equiv.subtypeEquiv (Submodule.orderIsoMapComap (motion q w u t.property)).toEquiv
    (fun _ => (incidence_iff hu hwz t.property).symm)

/-- 係数を含めて零点を表示する。右辺では t²=0 を仮定しない。 -/
def zeroEquiv (hz : q z = 0) (hw : q w = 1) (hu : polar q u z = 1)
    (hwz : polar q w z = 0) :
    ({r : R // r ^ 2 = 0} × {P : Submodule R M // onPlane q P ∧ z ∈ P}) ≃
    (Σ t : R, {P : Submodule R M // onPlane q P ∧ z + t • w ∈ P}) where
  toFun a := ⟨a.1.val,fixedParameter hu hwz a.1 a.2⟩
  invFun a :=
    let t : {r : R // r ^ 2 = 0} := ⟨a.1,square a.2.property.1 hz hw hwz a.2.property.2⟩
    (t,(fixedParameter hu hwz t).symm a.2)
  left_inv := by
    rintro ⟨t,P⟩
    exact Prod.ext rfl ((fixedParameter hu hwz t).symm_apply_apply P)
  right_inv := by
    rintro ⟨t,P⟩
    let r : {r : R // r ^ 2 = 0} := ⟨t,square P.property.1 hz hw hwz P.property.2⟩
    exact congrArg (Sigma.mk (β:=fun a : R =>
      {S : Submodule R M // onPlane q S ∧ z + a • w ∈ S}) t)
        ((fixedParameter hu hwz r).apply_symm_apply P)

section
open TrivSqZeroExt
attribute [local instance] TrivSqZeroExt.algebraBase

/-- 二重構造の一般点で現れる局所環の長さ。 -/
theorem length_dual (K : Type*) [Field K] :
    Module.length (DualNumber K) (DualNumber K) = 2 := by
  let i : K →ₗ[DualNumber K] DualNumber K :=
    { toFun := inr
      map_add' := fun x y => inr_add K x y
      map_smul' := by
        intro a x
        change inr (a.fst * x) = a * inr x
        ext <;> simp [mul_comm] }
  let p := Algebra.linearMap (DualNumber K) K
  have hi : Function.Injective i := inr_injective
  have hp : Function.Surjective p := fun x => ⟨inl x,rfl⟩
  have ex : Function.Exact i p := by
    intro x
    change x.fst = 0 ↔ ∃ a : K, (inr a : DualNumber K) = x
    constructor
    · intro hx
      exact ⟨x.snd,TrivSqZeroExt.ext hx.symm rfl⟩
    · rintro ⟨a,rfl⟩
      rfl
  have hK : Module.length (DualNumber K) K = 1 :=
    (Module.length_eq_of_surjective (R:=K) (S:=DualNumber K) (M:=K) hp).trans
      (Module.length_eq_one _ _)
  rw [Module.length_eq_add_of_exact i p hi hp ex,hK,one_add_one_eq_two]
end

#print axioms zeroEquiv
#print axioms length_dual
#print axioms incidence_iff
#print axioms unique
#print axioms square
end H4.Work.T17.Double
end
