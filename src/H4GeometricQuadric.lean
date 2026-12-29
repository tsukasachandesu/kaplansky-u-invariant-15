/-
Adapted in part from AxiomMath/Stacks, Variety/Geometrically/Integral.lean
and TauCetiProject/TauCeti, SchemeTheoreticImage/GeometricallyIntegral.lean.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import H4Projective

/-! Base change of the affine slice and geometric integrality of the
projective diagonal quadric. -/
noncomputable section
namespace Kap15.H4Coordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QuadricCycle.Chart MvPolynomial
open scoped TensorProduct
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 700000

variable {F : Type} [Field F] {m : ℕ} (a : Fin (m+3) → F)

set_option backward.isDefEq.respectTransparency false in
/-- Base extension commutes with imposing the two equations q = 0, X_last = 1. -/
def sliceBaseChange (E : Type) [Field E] [Algebra F E] :
    E ⊗[F] RingOf a lastForm ≃ₐ[E] RingOf (algebraMap F E ∘ a) lastForm := by
  refine (Algebra.TensorProduct.tensorQuotientEquiv (R := F) E _ E (defining a lastForm)).trans
    (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv F E) ?_)
  simp only [defining, lastSlice, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  simp [eqn, algebraTensorAlgEquiv_tmul]

theorem slice_tensor_domain [CharZero F] (ha : ∀ i, a i ≠ 0)
    (E : Type) [Field E] [Algebra F E] : IsDomain (E ⊗[F] RingOf a lastForm) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have h : ∀ i, (algebraMap F E ∘ a) i ≠ 0 := fun i => (map_ne_zero _).mpr (ha i)
  have := chart_field _ h
  have := affineDomain _ h
  exact (sliceBaseChange a E).injective.isDomain (sliceBaseChange a E)

/-- The field-valued test for geometric integrality, specialized from
StacksFrontier to the spectrum of an algebra. -/
theorem spec_geometricallyIntegral {A : Type} [CommRing A] [Algebra F A]
    (h : ∀ E : Type, ∀ [Field E] [Algebra F E], IsDomain (E ⊗[F] A)) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap F A))) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) (IsIntegral ·) :=
    ⟨fun e hX => have := hX; IsIntegral.of_isIso e.hom⟩
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro E _ _
  have := h E
  have : IsIntegral (Spec (.of (E ⊗[F] A))) := inferInstance
  exact IsIntegral.of_isIso ((pullbackSpecIso F E A).symm ≪≫ pullbackSymmetry _ _).hom

/-- Descent along a dense affine chart. We use the flat pullback of
schematic dominance directly, without forming the scheme-theoretic image. -/
theorem of_dense_chart {U X : Scheme.{0}} [IsIntegral X] [Nonempty U]
    (j : U ⟶ X) [QuasiCompact j] [IsOpenImmersion j] (p : X ⟶ Spec (.of F))
    (h : GeometricallyIntegral (j ≫ₛ p)) : GeometricallyIntegral p := by
  have : IsDominant j := ⟨j.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  constructor
  intro E _ g Z u v pb
  have : Flat u := MorphismProperty.of_isPullback pb.flip inferInstance
  have : IsIntegral (pullback j u) := h.geometrically_isIntegral g _ _
    ((IsPullback.of_hasPullback j u).paste_vert pb)
  let k := pullback.snd j u
  have := IsSchemeTheoreticallyDominant.isReduced k
  have hi := ((IrreducibleSpace.isIrreducible_univ _).image k k.continuous.continuousOn).closure
  rw [Set.image_univ, k.denseRange.closure_range] at hi
  have : IrreducibleSpace Z := (irreducibleSpace_def _).mpr hi
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

theorem projectBase_geometricallyIntegral [CharZero F] (ha : ∀ i, a i ≠ 0) :
    GeometricallyIntegral (projectBase a) := by
  have := chart_field a ha
  have := (projective_integral_open a ha).1
  have := affineDomain a ha
  have : IsOpenImmersion (into_projective a lastForm) := by
    rw [← sliceIso_ι]
    infer_instance
  have : Nonempty (affine a lastForm) := by unfold affine; infer_instance
  have : QuasiCompact (into_projective a lastForm) := by
    have : IsNoetherian (affine a lastForm) := by unfold affine; infer_instance
    infer_instance
  apply of_dense_chart (into_projective a lastForm)
  rw [chart_over_base]
  exact spec_geometricallyIntegral (slice_tensor_domain a ha)

#print axioms sliceBaseChange
#print axioms projectBase_geometricallyIntegral
end Kap15.H4Coordinates
end
