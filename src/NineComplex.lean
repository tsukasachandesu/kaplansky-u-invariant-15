import BPlane
import GeneralQuadric
import Extension
import Volume
import CliffordKernel
import ScaledComplex
import DifferentialRank

/-!
# Clifford data for the residual 9-form and the last 10-dimensional chart

Adapted from our Drop13 and the local collaboration's Gamma13, BPlane13,
ChartParity13 and CliffordComplex13. Here the even algebra has dimension
256. Six doublings put the differential in the existing ComplexData format.
-/

/-! The dimension nine version of the local Clifford frame argument in
tmp/kap15-mod8/Drop.lean. The same normalized frame is used in the two flags. -/

namespace Kap15.Drop9
open Index
open scoped TensorProduct

variable {K : Type} [Field K]

noncomputable def weights (b : Fin 10 → K) : Fin 9 → K :=
  Fin.cons (-(b (Fin.castSucc (Fin.last 8)))⁻¹ * b (Fin.last 9))
    (fun i => -(b (Fin.castSucc (Fin.last 8)))⁻¹ * b i.castSucc.castSucc)

theorem weights_ne {b : Fin 10 → K} (hb : ∀ i, b i ≠ 0) : ∀ i, weights b i ≠ 0 := by
  have hn := neg_ne_zero.mpr (inv_ne_zero (hb (Fin.castSucc (Fin.last 8))))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [weights] using mul_ne_zero hn (hb (Fin.last 9))
  · simpa [weights] using mul_ne_zero hn (hb j.castSucc.castSucc)

-- The tensor and radicand calculation here specializes the one used for
-- index preservation by @bigdegenenergy, now extracting the full frame.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R3.H3.R1.H2.lean (via LTS Wiki)
set_option maxHeartbeats 900000 in
theorem frame_of_drop [NeZero (2 : K)] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 4) a)) {b : Fin 10 → K}
    [hn : Fact (∀ r : ChartFrac K 7, r ^ 2 ≠ radicand (m := 7) b + 0 * r)]
    (drop : ¬ NoZeroDivisors (OddEven (n := 4) (fun i => algebraMap K (Chart (m := 7) b) (a i)))) :
    Frame (A := OddEven (n := 4) a) (weights b) := by
  let D := OddEven (n := 4) a
  let L := ChartFrac K 7
  let Q := Chart (m := 7) b
  let d := b (Fin.castSucc (Fin.last 8))
  let e := -d⁻¹ * b (Fin.last 9)
  let c := fun i : Fin 8 => -d⁻¹ * b i.castSucc.castSucc
  obtain ⟨hfin, hr, _⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  let : Module.Finite K D := hfin
  let : NoZeroDivisors D := hd
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := K)
    (by change 0 < Module.finrank K (OddEven (n := 4) a); rw [hr]; decide)
  have hδ : radicand (m := 7) b = algebraMap K L e + ∑ i : Fin 8,
      algebraMap K L (c i) * (algebraMap (ChartPoly K 7) L (MvPolynomial.X i)) ^ 2 := by
    dsimp [radicand, e, c, d, L]
    rw [mul_add, Finset.mul_sum, map_mul, map_neg, map_inv₀]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_neg, map_inv₀, mul_assoc]
  obtain ⟨hld, lift⟩ := mvPoly_pencil_induction 8 K D e c
  let : NoZeroDivisors (L ⊗[K] D) := hld
  have : Nontrivial (L ⊗[K] D) := Module.nontrivial_of_finrank_pos (R := L)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  let : IsDomain (L ⊗[K] D) := NoZeroDivisors.to_isDomain _
  let : DivisionRing (L ⊗[K] D) := divisionRingOfFiniteDimensional L (L ⊗[K] D)
  by_contra h
  have nosq : ∀ x : L ⊗[K] D, x * x ≠ algebraMap L (L ⊗[K] D) (radicand (m := 7) b) := by
    intro x hx
    rw [hδ] at hx
    exact h (lift x hx)
  have : NoZeroDivisors (Q ⊗[L] (L ⊗[K] D)) :=
    (nosquare_iff_quadratic_tensor (radicand (m := 7) b)).mpr nosq
  let iso := (cliffordEvenBaseChange (E := Q) a).trans (reassociate K L Q D)
  apply drop
  exact Function.Injective.noZeroDivisors iso iso.injective (map_zero _) (map_mul _)

end Kap15.Drop9

/-! Clifford generators for the nine- and ten-variable forms. -/

namespace Kap15.Hilbert
open CliffordAlgebra QuadraticMap PfTenKNEvenCliffordBaseChange
variable {F D : Type} [Field F] [Ring D] [Algebra F D]

theorem involution9 [NeZero (2 : F)] {V : Type} [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (v : Fin 9 → V) (l : List (Fin 9)) :
    involute (l.map (fun i => ι q (v i))).prod =
      (-1 : CliffordAlgebra q)^l.length * (l.map (fun i => ι q (v i))).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,map_mul,involute_ι,ih,List.length_cons,pow_succ]
    have h : Commute (ι q (v i)) ((-1 : CliffordAlgebra q)^l.length) :=
      (Commute.one_right _).neg_right.pow_right _
    rw [neg_mul,← mul_assoc,h.eq,mul_neg_one,neg_mul,mul_assoc]

set_option maxHeartbeats 700000 in
theorem gamma_a9 [NeZero (2 : F)] {a : Fin 9 → F} (ha : ∀ i, a i ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ γ : Fin 9 → OddEven (n := 4) a,
      (∀ i, γ i * γ i = algebraMap F (OddEven (n := 4) a) (c * a i)) ∧
      ∀ i j, i ≠ j → γ i * γ j + γ j * γ i = 0 := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  let q := weightedSumSquares F a
  let v := fun i : Fin 9 => (Pi.single i 1 : Fin 9 → F)
  let g := fun i => ι q (v i)
  have hsq (i) : g i * g i = algebraMap F (CliffordAlgebra q) (a i) := by
    unfold g
    rw [ι_sq_scalar]
    simp [q,v,weightedSumSquares_apply,Pi.single_apply]
  have anti (i j) (hij : i ≠ j) : g i * g j = -(g j * g i) := by
    apply eq_neg_of_add_eq_zero_left
    unfold g
    rw [ι_mul_ι_add_swap]
    have h : polar q (v i) (v j) = 0 := by
      simp only [q,polar,weightedSumSquares_apply,smul_eq_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro k _
      by_cases h : k = i
      · subst k; simp [v,Pi.single_eq_of_ne hij]
      · simp [v,Pi.single_eq_of_ne h]
    rw [h,map_zero]
  let l := (Finset.univ : Finset (Fin 9)).toList
  let z := (l.map g).prod
  have hn : l.Nodup := Finset.nodup_toList _
  have hl : l.length = 9 := by simp [l]
  have hz (i) : z * g i = g i * z := by
    have count : l.countP (fun j => decide (j ≠ i)) = 8 := by
      have c := hn.card_eq_countP (P := fun j => j ≠ i)
      simpa [l, Finset.filter_ne', Finset.card_erase_of_mem] using c.symm
    unfold z
    rw [Volume.move_letter g anti i l, count, show (8 : ℕ) = 2*4 by decide,pow_mul]
    simp
  have hi : involute z = -z := by
    have h := involution9 q v l
    rw [hl,show (-1 : CliffordAlgebra q)^9 = -1 by
      simpa using (show Odd 9 by decide).neg_one_pow (α := CliffordAlgebra q),neg_one_mul] at h
    exact h
  let c := (-1 : F)^(l.length.choose 2) * (l.map a).prod
  have hc : c ≠ 0 := by
    unfold c
    rw [← List.prod_toFinset a hn]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun i _ => ha i)
  have hz₂ : z*z = algebraMap F _ c := Volume.volume_sq g a hsq anti l hn
  let γ (i) : even q := ⟨z*g i,(mem_even_iff_involute_eq _ _).mpr (by
    rw [map_mul,hi,show involute (g i) = -g i from involute_ι _,neg_mul_neg])⟩
  have prod (i j) : ((γ i * γ j : even q) : CliffordAlgebra q) =
      z*z*(g i * g j) := by
    change z * g i * (z * g j) = _
    rw [mul_assoc,← mul_assoc (g i),← hz, mul_assoc,mul_assoc]
  refine ⟨c,hc,γ,?_,?_⟩
  · intro i
    apply Subtype.ext
    change ((γ i * γ i : even q) : CliffordAlgebra q) = algebraMap F (CliffordAlgebra q) (c*a i)
    rw [prod,hz₂,hsq,← map_mul]
  · intro i j hij
    apply Subtype.ext
    change ((γ i * γ j : even q) : CliffordAlgebra q) + ((γ j * γ i : even q) : CliffordAlgebra q) = 0
    rw [prod,prod,anti i j hij,mul_neg,neg_add_cancel]

theorem gamma_pair10 {b : Fin 10 → F} (hb : ∀ i, b i ≠ 0)
    (hf : Index.Frame (A := D) (Drop9.weights b)) :
    ∃ c : F, c ≠ 0 ∧ ∃ P Q : Fin 10 → D,
      (∀ i, P i * Q i = algebraMap F D (c * b i)) ∧
      (∀ i, Q i * P i = algebraMap F D (c * b i)) ∧
      (∀ i j, i ≠ j → P i * Q j + P j * Q i = 0) ∧
      ∀ i j, i ≠ j → Q i * P j + Q j * P i = 0 := by
  obtain ⟨g,hg,ht⟩ := hf
  let z := Fin.castSucc (Fin.last 8)
  let c := (b z)⁻¹
  let r : Fin 9 → Fin 10 := Fin.cons (Fin.last 9) (fun i => i.castSucc.castSucc)
  let P : Fin 10 → D := Fin.snoc (Fin.snoc (fun i : Fin 8 => g i.succ) 1) (g 0)
  let Q : Fin 10 → D := Fin.snoc (Fin.snoc (fun i : Fin 8 => -g i.succ) 1) (-g 0)
  have hw (i) : g i * g i = -algebraMap F D (c * b (r i)) := by
    rw [hg]
    cases i using Fin.cases <;> simp [Drop9.weights,c,z,r]
  have cases' (i : Fin 10) : (i = z ∧ P i = 1 ∧ Q i = 1) ∨
      ∃ k, i = r k ∧ P i = g k ∧ Q i = -g k := by
    cases i using Fin.lastCases with
    | last => right; exact ⟨0,by simp only [r,P,Q,Fin.cons_zero,Fin.snoc_last,and_self]⟩
    | cast i =>
      cases i using Fin.lastCases with
      | last => left; simp only [z,P,Q,Fin.snoc_castSucc,Fin.snoc_last,and_self]
      | cast j => right; exact ⟨j.succ,by simp [r,P,Q]⟩
  have hz : c*b z = 1 := inv_mul_cancel₀ (hb _)
  refine ⟨c,inv_ne_zero (hb _),P,Q,?_,?_,?_,?_⟩
  · intro i
    rcases cases' i with ⟨h,hp,hq⟩ | ⟨k,h,hp,hq⟩
    · rw [hp,hq,h,hz,map_one,one_mul]
    · rw [hp,hq,h,mul_neg,hw,neg_neg]
  · intro i
    rcases cases' i with ⟨h,hp,hq⟩ | ⟨k,h,hp,hq⟩
    · rw [hp,hq,h,hz,map_one,one_mul]
    · rw [hp,hq,h,neg_mul,hw,neg_neg]
  · intro i j hij
    rcases cases' i with ⟨hi,pi,qi⟩ | ⟨u,hi,pi,qi⟩ <;>
      rcases cases' j with ⟨hj,pj,qj⟩ | ⟨v,hj,pj,qj⟩
    · exact (hij (hi.trans hj.symm)).elim
    · rw [pi,qi,pj,qj,one_mul,mul_one,neg_add_cancel]
    · rw [pi,qi,pj,qj,one_mul,mul_one,add_neg_cancel]
    · have h : u ≠ v := fun h => hij (by rw [hi,hj,h])
      rw [pi,qi,pj,qj,mul_neg,mul_neg,ht u v h,neg_neg,add_neg_cancel]
  · intro i j hij
    rcases cases' i with ⟨hi,pi,qi⟩ | ⟨u,hi,pi,qi⟩ <;>
      rcases cases' j with ⟨hj,pj,qj⟩ | ⟨v,hj,pj,qj⟩
    · exact (hij (hi.trans hj.symm)).elim
    · rw [pi,qi,pj,qj,one_mul,mul_one,add_neg_cancel]
    · rw [pi,qi,pj,qj,one_mul,mul_one,neg_add_cancel]
    · have h : u ≠ v := fun h => hij (by rw [hi,hj,h])
      rw [pi,qi,pj,qj,neg_mul,neg_mul,ht u v h,neg_neg,add_neg_cancel]

theorem gamma_b10 {b : Fin 10 → F} (hb : ∀ i, b i ≠ 0)
    (hf : Index.Frame (A := D) (Drop9.weights b)) :
    ∃ c : F, c ≠ 0 ∧ ∃ γ : Fin 10 → Matrix (Fin 2) (Fin 2) D,
      (∀ i, γ i * γ i = algebraMap F (Matrix (Fin 2) (Fin 2) D) (c * b i)) ∧
      ∀ i j, i ≠ j → γ i * γ j + γ j * γ i = 0 := by
  obtain ⟨c,hc,P,Q,hp,hq,hp',hq'⟩ := gamma_pair10 hb hf
  let γ (i) : Matrix (Fin 2) (Fin 2) D := !![0,P i; Q i,0]
  refine ⟨c,hc,γ,?_,?_⟩
  · intro i
    change γ i * γ i = Matrix.diagonal (fun _ => algebraMap F D (c*b i))
    ext r s
    fin_cases r <;> fin_cases s <;> simp [γ,hp,hq]
  · intro i j hij
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [γ,hp' i j hij,hq' i j hij]

end Kap15.Hilbert

/-! Plane parity for the ten-variable form with an index bound of 8. -/

namespace Kap15.Hilbert
open Module QuadraticMap
open scoped TensorProduct

section
variable {K D : Type} [Field K] [Ring D] [Algebra K D]
theorem index_three_rank {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (h : IndexBound K 3 D) (hr : finrank K D = 256)
    (ρ : D →ₐ[K] End K V) : 128 ∣ finrank K V := by
  induction h with
  | division _ _ =>
    have h₁ := ActionRank.division ρ
    rw [hr] at h₁
    exact dvd_trans (by decide : 128 ∣ 256) h₁
  | @matrix R _ _ h _ =>
    have hfin : FiniteDimensional K R := by
      apply Module.finite_of_finrank_pos
      exact lt_of_lt_of_le (by decide : 0 < 4^3) h.dim_le
    have hdim : finrank K R = 64 := by
      rw [show finrank K (TwoMat R) = 2*2*finrank K R by
        simp [TwoMat, Module.finrank_matrix]] at hr
      omega
    have : Nontrivial R := Module.nontrivial_of_finrank_pos (R := K) (by rw [hdim];decide)
    have : NoZeroDivisors R := h.domain (by rw [hdim];decide)
    have h₁ := ActionRank.matrix ρ
    rw [hdim] at h₁
    exact h₁
  | equiv e _ ih =>
    exact ih (e.toLinearEquiv.finrank_eq.symm.trans hr) (ρ.comp e.symm.toAlgHom)

end

variable {E K D : Type} [Field E] [Field K] [Ring D] [Algebra E D]

theorem weights_map10 (b : Fin 10 → E) (f : E →+* K) (i : Fin 9) :
    f (Drop9.weights b i) = Drop9.weights (fun j => f (b j)) i := by
  cases i using Fin.cases <;> simp [Drop9.weights,map_inv₀]

theorem frame_map10 {b : Fin 10 → E} (hf : Index.Frame (A := D) (Drop9.weights b))
    {A : Type} [Ring A] [Algebra K A] (f : E →+* K) (j : D →+* A)
    (hj : ∀ r, j (algebraMap E D r) = algebraMap K A (f r)) :
    Index.Frame (A := A) (Drop9.weights (fun i => f (b i))) := by
  obtain ⟨g,hs,ht⟩ := hf
  refine ⟨fun i => j (g i),?_,?_⟩
  · intro i
    rw [← map_mul,hs,hj,weights_map10]
  · intro i l h
    rw [← map_mul,← map_mul,ht _ _ h,map_neg]

set_option maxHeartbeats 850000 in
theorem quarter_b10 [NeZero (2 : E)] [FiniteDimensional E D] {b : Fin 10 → E}
    (hb : ∀ i, b i ≠ 0) (hf : Index.Frame (A := D) (Drop9.weights b))
    {x y : Fin 10 → E} (li : LinearIndependent E ![x,y])
    (hx : (∑ i, b i * x i ^ 2) = 0) (hy : (∑ i, b i * y i ^ 2) = 0)
    (hxy : (∑ i, b i * x i * y i) = 0) :
    ∃ W : Submodule E D, 4 * finrank E W = finrank E D ∧ ∀ c, ∀ w ∈ W, c*w ∈ W := by
  let : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne _)
  let q := weightedSumSquares E b
  have hx' : q x = 0 := by simpa only [q,weightedSumSquares_apply,smul_eq_mul,pow_two] using hx
  have hy' : q y = 0 := by simpa only [q,weightedSumSquares_apply,smul_eq_mul,pow_two] using hy
  have hxy' : polar q x y = 0 := by
    rw [show (0 : E) = 2 * ∑ i, b i*x i*y i by rw [hxy,mul_zero]]
    simp only [q,polar,weightedSumSquares_apply,smul_eq_mul,Pi.add_apply,
      ← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨z,u,v,hz,hzx,hzy,hzu,hzv,hu,hv,hxv⟩ := orthogonal_partners q
    (diagonal_nondegenerate b hb) (by rw [Module.finrank_pi,Fintype.card_fin];decide) li
  obtain ⟨c,hc,P,Q,hs,ht,hp,hq⟩ := gamma_pair10 hb hf
  have hp' := paired_norm hs hp
  have hq' := paired_norm ht hq
  have hanti := pair_anti hp' hq' hzx hzy
  have hanti' := pair_anti hp' hq' hzx hzv
  rw [show polar (weightedSumSquares E b) x y = 0 from hxy',mul_zero,neg_zero,zero_mul,map_zero] at hanti
  rw [show polar (weightedSumSquares E b) x v = 0 from hxv,mul_zero,neg_zero,zero_mul,map_zero] at hanti'
  exact right_quarter (pair_nil hp' hq' hzx hx') (pair_nil hp' hq' hzy hy') hanti hanti'
    (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc hu)) (mul_ne_zero hc hz))
    (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc hv)) (mul_ne_zero hc hz))
    (pair_anti hp' hq' hzx hzu) (pair_anti hp' hq' hzy hzv)

set_option maxHeartbeats 850000 in
theorem b_plane_degree10 [NeZero (2 : E)] {b : Fin 10 → E} (hb : ∀ i, b i ≠ 0)
    (hind : IndexBound E 3 D) (hr : finrank E D = 256)
    (hf : Index.Frame (A := D) (Drop9.weights b))
    (K : Type) [Field K] [Algebra E K] [FiniteDimensional E K] (x y : Fin 10 → K)
    (li : LinearIndependent K ![x,y])
    (hx : (∑ i, algebraMap E K (b i)*x i^2) = 0)
    (hy : (∑ i, algebraMap E K (b i)*y i^2) = 0)
    (hxy : (∑ i, algebraMap E K (b i)*x i*y i) = 0) :
    2 ∣ finrank E K := by
  let f := algebraMap E K
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) f.injective
  have : Module.Finite E D := Module.finite_of_finrank_pos (by rw [hr];decide)
  let A := K ⊗[E] D
  let j : D →ₐ[E] A := Algebra.TensorProduct.includeRight
  have hj (s : E) : j (algebraMap E D s) = algebraMap K A (f s) := by
    rw [j.commutes,← IsScalarTower.algebraMap_apply E K A]
  have hr' : finrank K A = 256 := by unfold A; rw [Module.finrank_baseChange,hr]
  have hb' i : f (b i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hb i)
  have hf' := frame_map10 hf f j.toRingHom hj
  obtain ⟨W,hw,hs⟩ := quarter_b10 hb' hf' li hx hy hxy
  let W' := W.restrictScalars E
  let ρ := ActionRank.restrict ((Algebra.lmul E A).comp j) W'
    (fun d z hz => hs (j d) z hz)
  have : Module.Finite E A := Module.Finite.trans K A
  have hd : finrank E W' = finrank E K * 64 := by
    change finrank E W = _
    have h₀ : finrank K W = 64 := by omega
    rw [← Module.finrank_mul_finrank E K W,h₀]
  have hrank := index_three_rank hind hr ρ
  rw [hd] at hrank
  omega

end Kap15.Hilbert

/-!
# Plane parity for the second quadric over the first one's function field

The frame is first transported along an arbitrary field extension.
The index bound after adjoining the generic isotropic point of the
nine-dimensional form then gives exactly the parity predicate
needed by the curve degree argument.
-/

namespace Kap15.Hilbert
open Module Index
open scoped TensorProduct
variable {F : Type} [Field F] [NeZero (2 : F)] {a : Fin 9 → F} {b : Fin 10 → F}

theorem plane_of_bound9 (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := OddEven (n := 4) a) (Drop9.weights b))
    (E : Type) [Field E] [Algebra F E]
    (hi : IndexBound E 3 (OddEven (n := 4) (fun i => algebraMap F E (a i)))) :
    Curve.General.PlaneParity (fun i => algebraMap F E (b i)) := by
  let f := algebraMap F E
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) f.injective
  let C := OddEven (n := 4) (fun i => f (a i))
  let : Algebra F C := Algebra.compHom C f
  let : IsScalarTower F E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : OddEven (n := 4) a →ₐ[F] C :=
    ((cliffordEvenBaseChange (E := E) a).symm.toAlgHom.restrictScalars F).comp
      Algebra.TensorProduct.includeRight
  have ha' i : f (a i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (ha i)
  have hb' i : f (b i) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (hb i)
  have hf' := frame_map10 hf f j.toRingHom (fun r => j.commutes r)
  have hr : finrank E C = 256 :=
    (cliffordEven_finrank_and_center (n := 4) (fun i => f (a i)) ha').2.1
  exact b_plane_degree10 hb' hi hr hf'

theorem plane_on_chart9 (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 4) a))
    (hf : Frame (A := OddEven (n := 4) a) (Drop9.weights b))
    [Fact (∀ t : ChartFrac F 6, t ^ 2 ≠ radicand (m := 6) a + 0*t)] :
    Curve.General.PlaneParity (fun i => algebraMap F (Chart (m := 6) a) (b i)) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  let : Module.Finite F (OddEven (n := 4) a) := fin
  have : Nontrivial (OddEven (n := 4) a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr]; decide)
  have hi : IndexBound F 4 (OddEven (n := 4) a) := .division (le_refl 4) hr
  exact plane_of_bound9 ha hb hf _ (odd_bound_step (n := 4) (m := 6) a ha hi a ha
    (by decide) (by decide))

end Kap15.Hilbert

/-! The odd and even complexes with a 256-dimensional division algebra. -/

namespace Kap15.Hilbert
open Module Index
open scoped TensorProduct Pointwise
variable {F L D : Type} [Field F] [Field L] [Algebra F L] [Ring D] [Algebra F D]
    {n k : ℕ} {a : Fin n → F} {c : F}

section
variable {W : Type} [AddCommGroup W] [Module F W] {g : Fin n → End F W}
variable [FiniteDimensional F W] [FiniteDimensional F D] [Nontrivial D] [NoZeroDivisors D]

set_option maxHeartbeats 900000 in
theorem complex_of_generators9 [NeZero (2 : F)] (ha : ∀ i, a i ≠ 0) (hc : c ≠ 0)
    (hs : ∀ i, g i * g i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → g i * g j + g j * g i = 0)
    (ρ : D →ₐ[F] End F W) (hr : ∀ r i, ρ r * g i = g i * ρ r)
    (hd : finrank F D = 256) (hw : finrank F W = 256*k)
    (x : Fin n → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    Nonempty (ComplexData k (Submodule.span F (Set.range x))) := by
  suffices h₀ : Nonempty (ScaledComplex 256 k (Submodule.span F (Set.range x))) by
    obtain ⟨h₀⟩ := h₀
    obtain ⟨h₁⟩ := double_scaled h₀
    obtain ⟨h₂⟩ := double_scaled h₁
    obtain ⟨h₃⟩ := double_scaled h₂
    obtain ⟨h₄⟩ := double_scaled h₃
    exact four_copies h₄
  refine ⟨{ M := L ⊗[F] W
            T := layer W
            d := differential g x
            fg := layer_fg W
            rank := fun U hu => (layer_dim W U hu).trans (by rw [hw])
            action := layer_action W _
            div := ?_
            sub := differential_image hs ht x h
            sup := differential_kernel hc ha hs ht x }⟩
  intro U hu
  rw [← hd]
  exact differential_div ρ hr x U

end

set_option maxHeartbeats 800000 in
theorem complex_matrices9 [NeZero (2 : F)] [Nontrivial D] [NoZeroDivisors D]
    [FiniteDimensional F D] (ha : ∀ i, a i ≠ 0) (hc : c ≠ 0) (hd : finrank F D = 256)
    (γ : Fin n → Matrix (Fin k) (Fin k) D)
    (hs : ∀ i, γ i * γ i = algebraMap F (Matrix (Fin k) (Fin k) D) (c*a i))
    (ht : ∀ i j, i ≠ j → γ i * γ j + γ j * γ i = 0)
    (x : Fin n → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    Nonempty (ComplexData k (Submodule.span F (Set.range x))) := by
  let W := Fin k → D
  let g (i) : End F W := (γ i).vecMulLinear.restrictScalars F
  let ρ : D →ₐ[F] End F W := Algebra.lsmul F F W
  have hs' (i) : g i * g i = algebraMap F (End F W) (c*a i) := by
    apply LinearMap.ext
    intro v
    change Matrix.vecMul (Matrix.vecMul v (γ i)) (γ i) = (c*a i) • v
    rw [Matrix.vecMul_vecMul, hs, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul,
      Matrix.vecMul_one]
  have ht' (i j) (hij : i ≠ j) : g i*g j + g j*g i = 0 := by
    apply LinearMap.ext
    intro v
    change Matrix.vecMul (Matrix.vecMul v (γ j)) (γ i) +
      Matrix.vecMul (Matrix.vecMul v (γ i)) (γ j) = 0
    rw [Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,add_comm,← Matrix.vecMul_add,
      ht i j hij,Matrix.vecMul_zero]
  have hr (r i) : ρ r * g i = g i * ρ r := by
    apply LinearMap.ext
    intro v
    exact (Matrix.smul_vecMul r v (γ i)).symm
  have hw : finrank F W = 256*k := by
    simp [W,Module.finrank_pi_fintype,hd,mul_comm]
  exact complex_of_generators9 ha hc hs' ht' ρ hr hd hw x h

variable [NeZero (2 : F)]

set_option maxHeartbeats 700000 in
theorem complex_a9 {a : Fin 9 → F} (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (OddEven (n := 4) a))
    (x : Fin 9 → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    Nonempty (ComplexData 1 (Submodule.span F (Set.range x))) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  let : Module.Finite F (OddEven (n := 4) a) := fin
  have : Nontrivial (OddEven (n := 4) a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr];decide)
  obtain ⟨c,hc,γ,hs,ht⟩ := gamma_a9 ha
  let G (i) := Matrix.scalar (Fin 1) (γ i)
  apply complex_matrices9 ha hc (show finrank F (OddEven (n := 4) a) = 256 from hr) G _ _ x h
  · intro i
    unfold G
    rw [← map_mul,hs]
    rfl
  · intro i j hij
    unfold G
    rw [← map_mul,← map_mul,← map_add,ht i j hij,map_zero]

theorem complex_b10 {a : Fin 9 → F} {b : Fin 10 → F} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 4) a)) (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := OddEven (n := 4) a) (Drop9.weights b))
    (x : Fin 10 → L) (h : (∑ i, algebraMap F L (b i) * x i^2) = 0) :
    Nonempty (ComplexData 2 (Submodule.span F (Set.range x))) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  let : Module.Finite F (OddEven (n := 4) a) := fin
  have : Nontrivial (OddEven (n := 4) a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr];decide)
  obtain ⟨c,hc,γ,hs,ht⟩ := gamma_b10 hb hf
  exact complex_matrices9 hb hc hr γ hs ht x h

end Kap15.Hilbert
