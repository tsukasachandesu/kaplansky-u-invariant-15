import H4Eq8AlgebraicModel
import H4BEtale

/-! # Residue towers and the remaining birational defect

The tower induction never changes the quotient degree. A transcendental step
contributes the zero multiplier. Only at the endpoint do we compare models
with the same specified residue field.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.Stacks433
open H4.Generic.Cycles H4.LM.LogModel H4.LM.Bertini Hironaka
open H4.Work.T04.Hyperplane H4.Stacks433.Homogeneous
namespace H4.LM.Corrected.Pencil.Deformation
open ImageChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {n : ℕ} {P X Y : Scheme.{0}} {p : P ⟶ Spec (.of k)}

open IntermediateField Desingularization.Blowup
variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    {K L : Type} [Field K] [Field L] [Algebra K L]

theorem simple_model (T : Source p) (x : Spec (.of K) ⟶ T.Y) [SurjectiveOnStalks x] (d : ℤ)
    (hx : x (IsLocalRing.closedPoint K) = genericPoint T.Y) {a : L} (ha : a ≠ 0) :
    ∃ (W : Source p) (w : Spec (.of K⟮a⟯) ⟶ W.Y),
      SurjectiveOnStalks w ∧ (∀ t, w t = genericPoint W.Y) ∧
      w ≫ₘ W.f = Spec.map (CommRingCat.ofHom (algebraMap K K⟮a⟯)) ≫ₘ x ≫ₘ T.f ∧
      bareValue d W = (minpoly K a).natDegree • bareValue d T := by
  by_cases h : _root_.IsIntegral K a
  · exact algebraic_model T x d hx h ha
  exact ⟨ambient T,transcendental_model T x d hx (mt isAlgebraic_iff_isIntegral.mp h)⟩

theorem tower_model (T : Source p) (x : Spec (.of K) ⟶ T.Y) [SurjectiveOnStalks x] (d : ℤ)
    (hx : ∀ t, x t = genericPoint T.Y) (h : Equation.Tower K L n) :
    ∃ (W : Source p) (w : Spec (.of L) ⟶ W.Y),
      SurjectiveOnStalks w ∧ (∀ t, w t = genericPoint W.Y) ∧
      w ≫ₘ W.f = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ₘ x ≫ₘ T.f ∧
      bareValue d W = n • bareValue d T := by
  induction h with
  | base =>
    refine ⟨T,x,inferInstance,hx,?_,(one_smul _ _).symm⟩
    change _ = Spec.map (𝟙 (.of K)) ≫ₘ _
    rw [Spec.map_id,Category.id_comp]
  | equiv e _ ih =>
    obtain ⟨V,v,sv,gv,ev,vv⟩ := ih
    obtain ⟨q,sq,eq,gq⟩ := transport e V.f (x ≫ₘ T.f) v ev
    refine ⟨V,q,sq,?_,eq,vv⟩
    intro t
    exact (gq t (genericPoint _)).trans (gv _)
  | @simple E F _ _ _ _ _ _ m a ha _ ih =>
    obtain ⟨V,v,sv,gv,ev,vv⟩ := ih
    obtain ⟨W,w,sw,gw,ew,vw⟩ := simple_model V v d (gv _) ha
    refine ⟨W,w,sw,gw,?_,?_⟩
    · rw [ew,ev,← Category.assoc,← Spec.map_comp]
      rw [IsScalarTower.algebraMap_eq K E E⟮a⟯]
      rfl
    · rw [vw,vv,← mul_smul,Nat.mul_comm]

/-- Realize the degree multiple, including degree zero, over the specified point. -/
theorem residue_model (V : Source p) (r : Resolution p) (d : ℤ) :
    let a := genericPoint V.Y
    ∃ (T : Source p) (v : Spec (V.Y.residueField a) ⟶ T.Y),
      SurjectiveOnStalks v ∧ (∀ t, v t = genericPoint T.Y) ∧
      v ≫ₘ T.f = V.Y.fromSpecResidueField a ≫ₘ V.f ∧
      bareValue d T = V.degree • bareValue d (r.model V.image) := by
  let a := genericPoint V.Y
  let T := r.model V.image
  obtain ⟨u,su,gu,eu⟩ := inverse_point T.f (genericPoint T.Y) V.image
    (r.image V.image) (r.birational V.image)
  let := (V.f.residueFieldMap a).hom.toAlgebra
  obtain ⟨W,w,sw,gw,ew,vw⟩ :=
    tower_model (K := P.residueField (V.f a)) T u d gu (residue_tower V.f a)
  refine ⟨W,w,sw,gw,?_,?_⟩
  · rw [ew,eu]
    exact V.f.SpecMap_residueFieldMap_fromSpecResidueField a
  · rw [B.degree_residue,natCast_zsmul]
    exact vw

/-- Every degree defect has a single birational representative. The target `T`
is the model *after* all adjunctions, not the original resolution of the image. -/
theorem degree_blowup (V : Source p) (r : Resolution p) (d : ℤ) :
    ∃ (T A : Source p) (h : A.Y ⟶ T.Y) (J : T.Y.IdealSheafData),
      h ≫ₘ T.f = A.f ∧ IsProper h ∧ h (genericPoint A.Y) = genericPoint T.Y ∧
      Function.Bijective (h.residueFieldMap (genericPoint A.Y)).hom ∧
      genericPoint T.Y ∉ J.support ∧ IsBlowupAlongIdealSheaf h J ∧
      PC A V ∧ A.dim = V.dim ∧
      bareValue d A = bareValue d V ∧
      bareValue d T = V.degree • bareValue d (r.model V.image) ∧
      bareValue d V - V.degree • bareValue d (r.model V.image) = bareValue d A - bareValue d T := by
  let a := genericPoint V.Y
  let x := V.Y.fromSpecResidueField a
  let η := genericPoint (Spec (V.Y.residueField a))
  obtain ⟨T,v,sv,gv,ev,vv⟩ := residue_model V r d
  obtain ⟨A,g,h,z,J,eg,eh,pg,ph,ez,ez',gz,gh,bh,off,bl,hd,ch⟩ :=
    two_models V T x v ev η (Scheme.fromSpecResidueField_apply _ _) (gv η)
  have ca : PC A V := ch []
  have va : bareValue d A = bareValue d V := value_chain d ca
  exact ⟨T,A,h,J,eh,ph,gh,bh,off,bl,ca,hd,va,vv,by rw [va,vv]⟩

#print axioms simple_model
#print axioms tower_model
#print axioms residue_model
#print axioms degree_blowup
end H4.LM.Corrected.Pencil.Deformation
end
