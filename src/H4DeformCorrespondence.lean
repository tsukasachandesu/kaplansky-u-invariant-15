import H4DeformSection

/-! # Generic points of the fixed resolution and principalized correspondences -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Hironaka
open Desingularization.Blowup H4.LM H4.LM.LogModel H4.Stacks433 H4.Work.T06 H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {X Y : Scheme.{0}} {K : Type} [Field K]

theorem residue_cancel {S : Scheme.{0}} (z : S ⟶ X) [SurjectiveOnStalks z] (f : X ⟶ Y)
    (v : S ⟶ Y) (e : z ≫ₘ f = v) (η : S) (hv : Function.Bijective (v.residueFieldMap η).hom) :
    Function.Bijective (f.residueFieldMap (z η)).hom := by
  have hz := residueBijectiveOfStalkSurjective z η (z.stalkMap_surjective η)
  apply (Function.Bijective.of_comp_iff' hz _).mp
  change Function.Bijective ((f.residueFieldMap (z η) ≫ₘ z.residueFieldMap η).hom)
  subst v
  rw [Scheme.residueFieldMap_comp] at hv
  exact hv

variable [CharZero k]

/-- Both projections from a smooth model of the prescribed correspondence. -/
theorem resolve_section (V T : Source p) (x : Spec (.of K) ⟶ V.Y) [SurjectiveOnStalks x]
    (v : Spec (.of K) ⟶ T.Y) (hv : v ≫ₘ T.f = x ≫ₘ V.f)
    (η : Spec (.of K)) (hx : x η = genericPoint V.Y) :
    ∃ (A : Source p) (g : A.Y ⟶ V.Y) (h : A.Y ⟶ T.Y) (z : Spec (.of K) ⟶ A.Y),
      g ≫ₘ V.f = A.f ∧ h ≫ₘ T.f = A.f ∧ IsProper g ∧ IsProper h ∧
      z ≫ₘ g = x ∧ z ≫ₘ h = v ∧ z η = genericPoint A.Y ∧ SurjectiveOnStalks z ∧
      A.dim = V.dim ∧ ∀ ls : List (Line V.Y),
        Chain {w | B.ParityPencil.Projective w} ⟨A,ls.map (Line.pull g)⟩ ⟨V,ls⟩ := by
  obtain ⟨I,off,fac⟩ := relative_center V T x v hv
  obtain ⟨A,g,eg,pg,hi,hc,hd,ch⟩ := principal_chain V I (hx ▸ off η)
  obtain ⟨z,ez,hz⟩ := lift_generic g I.support.compl x off η hx
  obtain ⟨h,eh,he⟩ := fac g hc z ez η hz
  rw [eg] at eh
  have : IsProper (h ≫ₘ T.f) := by rw [eh]; infer_instance
  have : SurjectiveOnStalks (z ≫ₘ g) := by rw [ez]; infer_instance
  exact ⟨A,g,h,z,eg,eh,pg,IsProper.of_comp h T.f,ez,he,hz,
    SurjectiveOnStalks.of_comp z g,hd,ch⟩

set_option maxHeartbeats 120000

theorem spec_iso {R S : CommRingCat.{0}} (f : R ⟶ S) (e : Function.Bijective f.hom) :
    IsIso (Spec.map f) := by
  let i := (RingEquiv.ofBijective f.hom e).toCommRingCatIso
  have : IsIso f := show IsIso i.hom by infer_instance
  infer_instance

theorem inverse_point (f : X ⟶ Y) (a : X) (t : Y) (ht : f a = t)
    (e : Function.Bijective (f.residueFieldMap a).hom) :
    ∃ v : Spec (Y.residueField t) ⟶ X, SurjectiveOnStalks v ∧
      (∀ y, v y = a) ∧ v ≫ₘ f = Y.fromSpecResidueField t := by
  subst t
  let u := Spec.map (f.residueFieldMap a)
  have : IsIso u := spec_iso _ e
  refine ⟨inv u ≫ₘ X.fromSpecResidueField a,inferInstance,fun y => ?_,?_⟩
  · rw [Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply]
  · rw [Category.assoc,← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact IsIso.inv_hom_id_assoc u _

theorem one_residue (f : X ⟶ Y) (a : X) (h : f.residueDegree a = 1) :
    Function.Bijective (f.residueFieldMap a).hom := by
  let := (f.residueFieldMap a).hom.toAlgebra
  unfold Scheme.Hom.residueDegree at h
  rw [Algebra.finrank_eq_one_iff_bijective_algebraMap] at h
  exact h

omit [CharZero k] in
theorem degree_one_residue (V : Source p) (h : V.degree = 1) :
    Function.Bijective (V.f.residueFieldMap (genericPoint V.Y)).hom := by
  apply one_residue
  unfold Source.degree at h
  split at h
  · exact_mod_cast h
  · contradiction

omit [CharZero k] in
theorem target_point (V : Source p) (r : Resolution p) :
    let a := genericPoint V.Y
    let x := V.Y.fromSpecResidueField a
    let T := r.model V.image
    ∃ v : Spec (V.Y.residueField a) ⟶ T.Y, (∀ t, v t = genericPoint T.Y) ∧
      v ≫ₘ T.f = x ≫ₘ V.f ∧ (V.degree = 1 → SurjectiveOnStalks v) := by
  let a := genericPoint V.Y
  let T := r.model V.image
  obtain ⟨b,hb,eb,wb⟩ := inverse_point T.f (genericPoint T.Y) V.image
    (r.image V.image) (r.birational V.image)
  let u := Spec.map (V.f.residueFieldMap a)
  refine ⟨u ≫ₘ b,fun t => eb (u t),?_,?_⟩
  · rw [Category.assoc,wb]
    exact V.f.SpecMap_residueFieldMap_fromSpecResidueField a
  · intro h
    have : IsIso u := spec_iso _ (degree_one_residue V h)
    infer_instance

#print axioms residue_cancel
#print axioms resolve_section
#print axioms inverse_point
#print axioms degree_one_residue
#print axioms target_point
end H4.LM.Corrected.Pencil.Deformation
end
