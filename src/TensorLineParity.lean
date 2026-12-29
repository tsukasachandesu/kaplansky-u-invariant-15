import LineFormula
import ConicDescent

/-! The linear comparison over a line implies the transfer of the parity
condition to the field of a quadric, with a loss of one in dimension. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise TensorProduct

variable {F E K R T S : Type} [Field F] [Field E] [Field K] [Field R] [Field T] [CommRing S]
    [Algebra F K] [Algebra F E] [Algebra E R] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [IsScalarTower F E R]
    [Algebra F T] [Algebra K T] [IsScalarTower F K T]
    {X : Submodule F K} {D : Submodule E R} {d n k : ℕ} {a : Fin n → F}
    {U : Submodule F T}

theorem span_section [Algebra F S] [Algebra E S] [IsScalarTower F E S]
    (p : T →ₐ[F] S) (x : Fin n → T) (U : Submodule F T) (j : ℕ) :
    span E (p '' ((space F x ^ j * U : Submodule F T) : Set T)) =
      (span E (Set.range (fun i => p (x i))))^j * span E (p '' (U : Set T)) := by
  change span E (((space F x ^ j * U).map p.toLinearMap) : Set S) = _
  rw [Submodule.map_mul,Submodule.map_pow,space,Submodule.map_span,←Set.range_comp,
    Submodule.span_pow,Submodule.mul_def,span_span_of_tower,←span_mul_span,
    span_span_of_tower,←Submodule.span_pow]
  rfl

set_option maxHeartbeats 2000000 in
theorem LineFormula.parity [CharZero F]
    (h : LineFormula X D d)
    (hf : GrowthParity (k+1) a) (he : WeakParity (k+1) (fun i => algebraMap F E (a i)))
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (hx : Lead (d+1) (growth X) 2)
    (hD : D.FG) (x : Fin n → T) (hw1 : 1 ≤ space F x) (hu : U.FG)
    (ha : (∑ i, algebraMap F T (a i) * x i ^ 2) = 0)
    (hd : TailDeg (k+1) (sectionDim (extend K (space F x)) (extend K U))) :
    EvenSection k (sectionDim (extend K (space F x)) (extend K U)) := by
  let S := R ⊗[K] T
  let p : T →ₐ[F] S := (Algebra.TensorProduct.includeRight : T →ₐ[K] S).restrictScalars F
  let u := IsScalarTower.toAlgHom E R S
  have hb : (∑ i,algebraMap E S (algebraMap F E (a i)) * p (x i) ^ 2) = 0 := by
    have hq := congrArg p ha
    simpa only [map_sum,map_mul,map_pow,map_zero,AlgHom.commutes,
      IsScalarTower.algebraMap_apply F E S] using hq
  have hu' : (span E (p '' (U : Set T))).FG := (hu.map p.toLinearMap).span
  refine conic_descent hf he hX h1 hg hx rfl hw1 hu ha hb (hD.map u.toLinearMap) hu' ?_ hd
  intro j
  have hj := h.lift (((space_fg x).pow j).mul hu)
  change ∀ᶠ i in atTop, cutSeq (X.map (IsScalarTower.toAlgHom F K T).toLinearMap)
    (space F x) U d i j = 2 * dim ((D.map u.toLinearMap)^(i+d) *
    (span E (p '' ((space F x ^ j * U : Submodule F T) : Set T)))) -
    dim (extend K (space F x ^ j * U)) at hj
  rw [span_section,extend_product,extend_pow] at hj
  exact hj

#print axioms LineFormula.parity
end Kap15.Hilbert
end
