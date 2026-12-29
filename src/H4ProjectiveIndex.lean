import H4Height
import CenterTensors
import H4ProjectiveField

/-! Index reduction over the actual function field of Proj. First transport
an exact division presentation across a field isomorphism, then use the
chart comparison which respects the original structure morphism. -/
noncomputable section
namespace Kap15.H4Index
open Index H4Coordinates QuadricCycle.Chart CliffordAlgebra PfTenKNEvenCliffordBaseChange
open scoped TensorProduct

variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A] {i j n m : ℕ}

theorem Exact.of_bijective (h : Exact K i A) (L : Type) [Field L] [Algebra K L]
    (he : Function.Bijective (algebraMap K L)) : After K L A i := by
  induction h with
  | @division D _ _ _ _ _ hd =>
    let e : K ≃ₐ[K] L := AlgEquiv.ofBijective (Algebra.ofId K L) he
    let s : (L ⊗[K] D) ≃ₐ[K] D :=
      (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans (Algebra.TensorProduct.lid K D)
    have : NoZeroDivisors (L ⊗[K] D) :=
      Function.Injective.noZeroDivisors s s.injective (map_zero _) (map_mul _)
    have hD : Module.finrank L (L ⊗[K] D) = 4^i := by rw [Module.finrank_baseChange,hd]
    have : Nontrivial (L ⊗[K] D) := Module.nontrivial_of_finrank_pos (R := L)
      (by rw [hD]; positivity)
    exact .division hD
  | @matrix D _ _ _ ih => exact .equiv (matrixTensorEquiv K L D) (.matrix ih)
  | equiv e _ ih => exact .equiv (extendEquiv L e) ih

theorem transport_odd [NeZero (2 : K)] (a : Fin (2*n+1) → K)
    (h : Exact K i (OddEven a)) {L : Type} [Field L] (e : K ≃+* L) :
    Exact L i (OddEven (fun k => e (a k))) := by
  let : Algebra K L := e.toRingHom.toAlgebra
  exact .equiv (cliffordEvenBaseChange (E := L) a) (h.of_bijective L e.bijective)

set_option maxHeartbeats 800000 in
/-- Change of the actual exponent on extension to F(Q(b)). Neither index at
the target nor a homomorphism from the even Clifford algebra is assumed. -/
theorem projectiveStep [CharZero K] (a : Fin (2*n+1) → K) (ha : ∀ k, a k ≠ 0)
    (hi : Exact K i (OddEven a)) (b : Fin (m+3) → K) (hb : ∀ k, b k ≠ 0) :
    letI := chart_field b hb
    letI := (projective_integral_open b hb).1
    ∃ j, Exact (projective b).functionField j
      (OddEven (fun k => projectiveBaseMap b hb (a k))) ∧ Change (m+3) i j := by
  have := chart_field b hb
  have := (projective_integral_open b hb).1
  have : NeZero (2 : Chart b) :=
    NeZero.nat_of_injective (n := 2) (algebraMap K (Chart b)).injective
  obtain ⟨j,hj,step⟩ := oddStep a ha hi b hb
  refine ⟨j,?_,step⟩
  have eq : (fun k => projectiveBaseMap b hb (a k)) =
      (fun k => projectiveField b hb (algebraMap K (Chart b) (a k))) :=
    funext fun k => (projectiveField_const b hb (a k)).symm
  rw [eq]
  exact transport_odd (n := n) _ hj (projectiveField b hb)

variable [CharZero K] [Nontrivial A] [Module.Finite K A] [NoZeroDivisors A]
  (b : Fin (m+3) → K) (hb : ∀ k, b k ≠ 0)
  [hn : Fact (∀ t : ChartFrac K m, t^2 ≠ radicand b + 0*t)]

include hb in
set_option maxHeartbeats 750000 in
/-- The converse uses the hyperbolic plane split by the generic point. A
homomorphism into a surviving division ring would give matrix units in it. -/
theorem loss_iff :
    ¬ StaysDivision K (Chart b) A ↔ Nonempty (even (Diag b) →ₐ[K] A) := by
  constructor
  · intro h
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    obtain ⟨g,hs,ht⟩ := frame b h
    exact ⟨fromFrame b hb g hs ht⟩
  rintro ⟨f⟩ h
  let L := Chart b
  have : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) (algebraMap K L).injective
  let : Invertible (2 : L) := invertibleOfNonzero (NeZero.ne _)
  have : Nontrivial (L ⊗[K] A) := Module.nontrivial_of_finrank_pos (R := L)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  have : NoZeroDivisors (L ⊗[K] A) := h
  obtain ⟨c,hc,⟨e⟩⟩ := chart_residual b hb
  let iso := (evenEquivOfIsometry e).trans (diagonalPlane c (hc 0))
  let u : (L ⊗[K] even (Diag b)) →ₐ[L] (L ⊗[K] A) :=
    Algebra.TensorProduct.map (AlgHom.id L L) f
  exact no_two_matrix_hom (u.comp (iso.symm.trans (cliffordEvenBaseChange (E := L) b)).toAlgHom)

include hb in
/-- Full index formula for the division representative A. If j is the
exponent over the chart, the index is 2^j, and the criterion uses C₀(b)
and A over K itself. -/
theorem indexFormula (hd : Module.finrank K A = 4^i)
    (hc : ScalarCenter K A) :
    ∃ j, After K (Chart b) A j ∧ Change (m+3) i j ∧
      (j ≠ i ↔ Nonempty (even (Diag b) →ₐ[K] A)) := by
  obtain ⟨j,hj,step⟩ := (Exact.division hd).extend b hb (hc.base _)
  refine ⟨j,hj,step,?_⟩
  rw [← loss_iff b hb]
  let L := Chart b
  have hdim : Module.finrank L (L ⊗[K] A) = 4^i := by rw [Module.finrank_baseChange,hd]
  have : Nontrivial (L ⊗[K] A) :=
    Module.nontrivial_of_finrank_pos (R := L) (by rw [hdim]; positivity)
  constructor
  · intro ne stay
    have : NoZeroDivisors (L ⊗[K] A) := stay
    exact ne (hj.unique (.division hdim))
  · rintro loss rfl
    exact loss (hj.bound.domain hdim.le)

omit hn in
include hb in
set_option maxHeartbeats 750000 in
/-- Index reduction for an actual central division algebra over K(Q(b)).
The hypothesis on dimension records its original index 2^i. -/
theorem projectiveFormula [Algebra.IsCentral K A] (hd : Module.finrank K A = 4^i) :
    letI := chart_field b hb
    letI := (projective_integral_open b hb).1
    letI := (projectiveBaseMap b hb).toAlgebra
    ∃ j, After K (projective b).functionField A j ∧ Change (m+3) i j ∧
      (j ≠ i ↔ Nonempty (even (Diag b) →ₐ[K] A)) := by
  have := chart_field b hb
  have hc : ScalarCenter K A := by
    intro x hx
    exact (Algebra.IsCentral.mem_center_iff K).mp
      (Subalgebra.mem_center_iff.mpr fun y => (hx y).symm)
  obtain ⟨j,hj,step,test⟩ := indexFormula b hb hd hc
  have := (projective_integral_open b hb).1
  let : Algebra K (projective b).functionField := (projectiveBaseMap b hb).toAlgebra
  let e := projectiveAlgEquiv b hb
  let L := (projective b).functionField
  let : Algebra (Chart b) L := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower K (Chart b) L :=
    IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  exact ⟨j,.equiv (reassociate K (Chart b) L A) (hj.of_bijective L e.bijective),step,test⟩

#print axioms projectiveFormula
#print axioms projectiveStep
#print axioms indexFormula
end Kap15.H4Index
end
