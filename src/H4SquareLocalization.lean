import H4AffineSquare
import H4BoundarySquare

/-! Projective generation is equivalent to vanishing on a single affine chart.
The affine statement has no pullback or field extension in its formulation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Kap15.H4Coordinates.Cuts
open QuadricCycle.Chart H4.Generic.Cycles H4.Generic.Cycles.Product

theorem spans_two_iff {F E : Type} [Field F] [Field E] [CharZero F] {m : ℕ}
    (a : Fin (m+6) → F) (g : Spec (.of E) ⟶ Spec (.of F)) (ha : ∀ i, a i ≠ 0) :
    Spans 2 (doubleCut a g ha) ↔ AffineTwoZero (firstAffine (extForm a g)) :=
  ⟨affine_of_spans a g ha,spans_of_affine a g ha (boundary_square a g ha)⟩

/-- Integral CH² of the affine quadric a₀ + ∑ aᵢ Xᵢ² = 0 for i > 0. -/
def AffineVanishing : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {m : ℕ}, 9 ≤ m+5 →
    ∀ (a : Fin (m+5) → F), (∀ i, a i ≠ 0) → AffineTwoZero (firstAffine a)

theorem squareGeneration_iff_affine : SquareGeneration ↔ AffineVanishing := by
  constructor
  · intro Fgen K _ _ m hr a ha
    let g := Spec.map (𝟙 (CommRingCat.of K))
    have h := affine_of_spans a g ha (Fgen hr a ha g)
    unfold extForm g at h
    rw [Spec.preimage_map] at h
    exact h
  · intro h K _ _ m hr a ha L _ f
    obtain _ | m := m
    · omega
    let := (Spec.preimage f).hom.toAlgebra
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    exact (spans_two_iff a f ha).mpr (h hr (extForm a f) (ext_ne a f ha))

#print axioms spans_two_iff
#print axioms squareGeneration_iff_affine
end Kap15.H4Coordinates.Cuts
end
