import H4DeformAmbient
import H4ResidueHeight
import H4Work03ProperCancel

/-! # Detecting the generic point after adjoining a transcendental element

Read the dimension of the closure directly from the prescribed field.
This avoids choosing a fraction field or an inverse on the affine line chart.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.ResidueHeight
open Algebra
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k K L : Type} [Field k] [Field K] [Field L]

theorem finite_tr {X : Scheme.{0}} (b : X ⟶ Spec (.of k)) [LocallyOfFiniteType b] (x : X) :
    tr (X.fromSpecResidueField x ≫ₘ b) < Cardinal.aleph0 := by
  obtain ⟨Z,i,hZ,hi,rfl⟩ := existsIntegralClosure x
  rw [← tr_map b i _ (by rw [residueDegree_one];decide)]
  let j := Z.residue (genericPoint Z)
  have he : fieldDegree j.hom = 1 := fieldDegree_one_of_surjective _ (Z.residue_surjective _)
  rw [Scheme.fromSpecResidueField,Category.assoc]
  rw [tr_finite (K := Z.functionField) (L := Z.residueField (genericPoint Z))
    (eta Z ≫ₘ i ≫ₘ b) j (by rw [he]; decide)]
  exact (krullDim_trdeg (i ≫ₘ b)).2

theorem point_height {X : Scheme.{0}} (b : X ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (x : Spec (.of K) ⟶ X) [SurjectiveOnStalks x] :
    Order.height (x (IsLocalRing.closedPoint K)) = ((tr (x ≫ₘ b)).toNat : ℕ∞) ∧
    tr (x ≫ₘ b) < Cardinal.aleph0 := by
  let f := Scheme.stalkClosedPointTo x
  let j := Scheme.descResidueField f
  have hj : Function.Surjective j.hom := by
    intro z
    obtain ⟨t,ht⟩ := (stalkClosedPointIso (.of K)).commRingCatIsoToRingEquiv.surjective z
    obtain ⟨r,hr⟩ := x.stalkMap_surjective (IsLocalRing.closedPoint K) t
    refine ⟨X.residue _ r,?_⟩
    rw [← ht,← hr]
    exact congr($(Scheme.residue_descResidueField f).hom r)
  have h := tr_finite (X.fromSpecResidueField (x (IsLocalRing.closedPoint K)) ≫ₘ b) j
    (by rw [fieldDegree_one_of_surjective _ hj];decide)
  rw [← Category.assoc,Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField] at h
  rw [h]
  exact ⟨tr_point _ _,finite_tr _ _⟩

theorem tr_increase [Algebra K L] (x : Spec (.of K) ⟶ Spec (.of k))
    (nt : ¬ Algebra.IsAlgebraic K L)
    (fin : tr (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ₘ x) < Cardinal.aleph0) :
    (tr x).toNat < (tr (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ₘ x)).toNat := by
  unfold tr at *
  rw [Spec.preimage_comp, Spec.preimage_map] at fin ⊢
  let := (Spec.preimage x).hom.toAlgebra
  let := (Spec.preimage x ≫ₘ CommRingCat.ofHom (algebraMap K L)).hom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← trdeg_add_eq k K (A := L)] at fin ⊢
  obtain ⟨hk,hl⟩ := Cardinal.add_lt_aleph0_iff.mp fin
  rw [Cardinal.toNat_add hk hl]
  exact Nat.lt_add_of_pos_right (Cardinal.toNat_pos.mpr ⟨mt trdeg_eq_zero_iff.mp nt,hl⟩)

variable {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} (V : Source p)

theorem generic_of_increase [Algebra K L] (nt : ¬ Algebra.IsAlgebraic K L)
    (x : Spec (.of K) ⟶ V.Y) [SurjectiveOnStalks x]
    (hx : x (IsLocalRing.closedPoint K) = genericPoint V.Y)
    (W : Source p) (hw : W.dim ≤ V.dim + 1)
    (y : Spec (.of L) ⟶ W.Y) [SurjectiveOnStalks y]
    (hy : y ≫ₘ W.f = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ₘ x ≫ₘ V.f) :
    ∀ t, y t = genericPoint W.Y := by
  obtain ⟨ex,_⟩ := point_height (V.f ≫ₘ p) x
  obtain ⟨ey,fin⟩ := point_height (W.f ≫ₘ p) y
  rw [hx] at ex
  rw [← Category.assoc,hy,Category.assoc,Category.assoc] at ey fin
  have lt := tr_increase _ nt fin
  intro t
  obtain rfl : t = IsLocalRing.closedPoint L := Subsingleton.elim _ _
  by_contra hn
  have a := Order.height_add_one_le (Low.strict_generic hn)
  have b := ENat.toNat_le_toNat a W.finiteDim
  rw [ey,← ENat.natCast_one,← ENat.natCast_add,ENat.toNat_natCast] at b
  unfold Source.dim at hw
  rw [ex,ENat.toNat_natCast] at hw
  omega

#print axioms finite_tr
#print axioms point_height
#print axioms tr_increase
#print axioms generic_of_increase
end H4.LM.Corrected.Pencil.Deformation
end
