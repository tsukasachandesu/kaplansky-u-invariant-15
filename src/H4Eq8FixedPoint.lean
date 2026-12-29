import H4Eq8Unit
import Mathlib.AlgebraicGeometry.ResidueField

/-! # Stalk and residue actions at a fixed point of a scheme automorphism -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {X T : Scheme.{0}} {σ : X ⟶ X} {x : X} (hx : σ x = x)

/-- Pullback on germs, with source and target identified by the fixed point equality. -/
def fixedStalk (hx : σ x = x) : X.presheaf.stalk x ⟶ X.presheaf.stalk x :=
  (X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ σ.stalkMap x

/-- The induced endomorphism on the actual residue field of the ambient scheme. -/
def fixedField (hx : σ x = x) : X.residueField x ⟶ X.residueField x :=
  (X.residueFieldCongr hx.symm).hom ≫ σ.residueFieldMap x

instance [IsIso σ] : IsIso (fixedField hx) := by
  unfold fixedField
  infer_instance

theorem fixed_residue : X.residue x ≫ fixedField hx = fixedStalk hx ≫ X.residue x := by
  rw [fixedField, fixedStalk, Scheme.residue_residueFieldCongr_assoc,
    Scheme.residue_residueFieldMap, Category.assoc]

theorem fixed_point : Spec.map (fixedField hx) ≫ X.fromSpecResidueField x =
    X.fromSpecResidueField x ≫ σ := by
  simp [fixedField]

/-- Pullbacks of germs on the fixed base are fixed. -/
theorem fixed_pull (g : X ⟶ T) (hg : σ ≫ g = g) :
    g.stalkMap x ≫ fixedStalk hx = g.stalkMap x := by
  rw [fixedStalk, g.stalkMap_congr_point_assoc x (σ x) hx.symm, ← Scheme.Hom.stalkMap_comp,
    Scheme.Hom.stalkMap_congr_hom _ _ hg]
  erw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Germs on a moving parameter space transform by its action. -/
theorem fixed_parameter (g : X ⟶ T) {τ : T ⟶ T} (hg : σ ≫ g = g ≫ τ)
    (hy : τ (g x) = g x) : g.stalkMap x ≫ fixedStalk hx = fixedStalk hy ≫ g.stalkMap x := by
  rw [fixedStalk, g.stalkMap_congr_point_assoc x (σ x) hx.symm, ← Scheme.Hom.stalkMap_comp,
    Scheme.Hom.stalkMap_congr_hom _ _ hg, Scheme.Hom.stalkMap_comp, fixedStalk, Category.assoc]
  dsimp only [TopCat.Presheaf.stalkCongr]
  erw [TopCat.Presheaf.stalkSpecializes_comp_assoc]
  rfl

/-- Construct a nontrivial residue automorphism over `T`, together with its eigenvector. -/
theorem fixed_moving [IsIso σ] [IsDomain (X.presheaf.stalk x)]
    [IsNoetherianRing (X.presheaf.stalk x)] [CharZero (X.residueField x)]
    (g : X ⟶ T) (hg : σ ≫ g = g) {e t : X.presheaf.stalk x}
    (he : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = Ideal.span {e})
    (a : T.presheaf.stalk (g x)) (ha : g.stalkMap x a ≠ 0) (ha' : ¬IsUnit (g.stalkMap x a))
    (ht : t ≠ 0) (ht' : ¬IsUnit t) {n : ℕ} (hn : 0 < n) (hs : fixedStalk hx t = 2 ^ n * t) :
    ∃ ρ : X.residueField x ⟶ X.residueField x, IsIso ρ ∧
      Spec.map ρ ≫ X.fromSpecResidueField x = X.fromSpecResidueField x ≫ σ ∧
      Spec.map ρ ≫ X.fromSpecResidueField x ≫ g = X.fromSpecResidueField x ≫ g ∧
      ∃ (m : ℕ) (z : X.residueField x), 0 < m ∧ z ≠ 0 ∧ ρ z = 2 ^ m * z ∧ ρ z ≠ z := by
  refine ⟨fixedField hx, inferInstance, fixed_point hx, ?_, ?_⟩
  · rw [← Category.assoc, fixed_point hx, Category.assoc, hg]
  · exact moving_residue he (X.residue x).hom ha ha' ht ht' (fixedStalk hx).hom
      (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (fixed_pull hx g hg)) a) hn hs
      (fixedField hx).hom (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (fixed_residue hx)))

#print axioms fixed_residue
#print axioms fixed_point
#print axioms fixed_pull
#print axioms fixed_parameter
#print axioms fixed_moving

end H4.LM.Corrected.Pencil.Deformation
end
