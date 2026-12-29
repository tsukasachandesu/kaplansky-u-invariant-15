import H4FactorDivisor
import H4GeometricQuadric

/-! The coordinate ring of the inverse image of an affine open under
extension of scalars. We use the same pullback map as the cut cycles. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 350000

theorem range_map {S T U Y : Scheme.{0}} (g' : T ⟶ S) (q : U ⟶ S)
    (g : T ⟶ S) (s : Y ⟶ S) (j : U ⟶ Y) [IsOpenImmersion j]
    (e : g' ≫ₛ 𝟙 S = 𝟙 T ≫ₛ g) (w : q ≫ₛ 𝟙 S = j ≫ₛ s) :
    (pullback.map g' q g s (𝟙 T) j (𝟙 S) e w).opensRange =
      pullback.snd g s ⁻¹ᵁ j.opensRange := by
  apply TopologicalSpace.Opens.ext
  change Set.range (pullback.map g' q g s (𝟙 T) j (𝟙 S) e w) = _
  rw [Scheme.Pullback.range_map]
  exact Set.inter_eq_self_of_subset_right (fun z _ => ⟨_,rfl⟩)

variable {F E A : Type} [Field F] [Field E] [CommRing A] [Algebra F A]
  {Y : Scheme.{0}}

private theorem affine_factor {B : Type} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] {X : Scheme.{0}} [IsIntegral X]
    (j : Spec (.of B) ⟶ X) [IsOpenImmersion j] :
    Nonempty j.opensRange ∧ IsAffineOpen j.opensRange ∧
      UniqueFactorizationMonoid Γ(X,j.opensRange) := by
  have hn : Nonempty j.opensRange := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (.of B)))
    exact ⟨⟨j x,x,rfl⟩⟩
  refine ⟨hn,isAffineOpen_opensRange j,?_⟩
  have e := j.appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of B)
  rw [Scheme.Hom.image_top_eq_opensRange] at e
  exact e.commRingCatIsoToRingEquiv.symm.toMulEquiv.uniqueFactorizationMonoid
    (inferInstance : UniqueFactorizationMonoid B)

set_option backward.isDefEq.respectTransparency false in
theorem factorial_inverse_image (g : Spec (.of E) ⟶ Spec (.of F)) (s : Y ⟶ Spec (.of F))
    [IsIntegral (pullback g s)] (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (hj : j ≫ₛ s = Spec.map (CommRingCat.ofHom (algebraMap F A)))
    (h : letI := (Spec.preimage g).hom.toAlgebra
         IsDomain (E ⊗[F] A) ∧ UniqueFactorizationMonoid (E ⊗[F] A)) :
    let U := pullback.snd g s ⁻¹ᵁ j.opensRange
    Nonempty U ∧ IsAffineOpen U ∧ UniqueFactorizationMonoid Γ(pullback g s,U) := by
  let := (Spec.preimage g).hom.toAlgebra
  have hd : IsDomain (E ⊗[F] A) := h.1
  have hf : UniqueFactorizationMonoid (E ⊗[F] A) := h.2
  let k := (pullbackSpecIso F E A).inv ≫ₛ pullback.map _ _ g s (𝟙 _) j (𝟙 _)
    (by rw [Category.comp_id,Category.id_comp]; exact Spec.map_preimage g)
    (by rw [Category.comp_id,hj])
  have e := affine_factor (B := E ⊗[F] A) k
  unfold k at e
  rw [Scheme.Hom.opensRange_comp_of_isIso,range_map] at e
  exact e

#print axioms factorial_inverse_image
end Kap15.H4Coordinates.Cuts
end
