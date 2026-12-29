import H4DeformGraph
import H4DeformCorrespondence

/-! # Two models: an actual principalized correspondence and one arbitrary blowup -/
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

/-- Every proper birational map between these sources, not only a principalization,
is the blowup of an ideal missing the generic point. -/
theorem birational_blowup (A T : Source p) (f : A.Y ⟶ T.Y) (hf : f ≫ₘ T.f = A.f)
    (he : f (genericPoint A.Y) = genericPoint T.Y)
    (hb : Function.Bijective (f.residueFieldMap (genericPoint A.Y)).hom) :
    ∃ I : T.Y.IdealSheafData, genericPoint T.Y ∉ I.support ∧ IsBlowupAlongIdealSheaf f I := by
  obtain ⟨v,_,hv,ev⟩ := inverse_point f _ _ he hb
  let η := genericPoint (Spec (T.Y.residueField (genericPoint T.Y)))
  exact graph_blowup A T f hf (T.Y.fromSpecResidueField (genericPoint T.Y)) v η
    (Scheme.fromSpecResidueField_apply _ _) (hv η) ev

variable [CharZero k]

/-- Keep the original field-valued maps, the left chain and the *actual* right morphism. -/
theorem two_models (V T : Source p) (x : Spec (.of K) ⟶ V.Y) [SurjectiveOnStalks x]
    (v : Spec (.of K) ⟶ T.Y) [SurjectiveOnStalks v] (hv : v ≫ₘ T.f = x ≫ₘ V.f)
    (η : Spec (.of K)) (hx : x η = genericPoint V.Y) (ht : v η = genericPoint T.Y) :
    ∃ (A : Source p) (g : A.Y ⟶ V.Y) (h : A.Y ⟶ T.Y) (z : Spec (.of K) ⟶ A.Y)
      (J : T.Y.IdealSheafData),
      g ≫ₘ V.f = A.f ∧ h ≫ₘ T.f = A.f ∧ IsProper g ∧ IsProper h ∧
      z ≫ₘ g = x ∧ z ≫ₘ h = v ∧ z η = genericPoint A.Y ∧
      h (genericPoint A.Y) = genericPoint T.Y ∧
      Function.Bijective (h.residueFieldMap (genericPoint A.Y)).hom ∧
      genericPoint T.Y ∉ J.support ∧ IsBlowupAlongIdealSheaf h J ∧
      A.dim = V.dim ∧ ∀ ls : List (Line V.Y),
        Chain {w | B.ParityPencil.Projective w} ⟨A,ls.map (Line.pull g)⟩ ⟨V,ls⟩ := by
  obtain ⟨A,g,h,z,eg,eh,pg,ph,ez,ev,hz,sz,hd,ch⟩ := resolve_section V T x v hv η hx
  obtain ⟨J,off,bl⟩ := graph_blowup A T h eh v z η ht hz ev
  refine ⟨A,g,h,z,J,eg,eh,pg,ph,ez,ev,hz,?_,?_,off,bl,hd,ch⟩
  · rw [← hz,← Scheme.Hom.comp_apply,ev,ht]
  · rw [← hz]
    exact residue_cancel z h v ev η (residueBijectiveOfStalkSurjective v η (v.stalkMap_surjective η))

open Truncated H4.Stacks433.A3
variable [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]

/-- A reduction for every degree. The right projection is not asserted to preserve
correction classes. When the degree is one it is a single, possibly singular-centre blowup. -/
theorem model_difference (V : Source p) (r : Resolution p) :
    let T := r.model V.image
    let C := corrected (B.canonical p)
    ∃ (A : Source p) (h : A.Y ⟶ T.Y) (γ : C.M (Corrected.codim V + 3)),
      h ≫ₘ T.f = A.f ∧ IsProper h ∧ h (genericPoint A.Y) = genericPoint T.Y ∧
      PC A V ∧ Corrected.codim A = Corrected.codim V ∧
      (V.degree = 1 → ∃ J : T.Y.IdealSheafData, genericPoint T.Y ∉ J.support ∧
        IsBlowupAlongIdealSheaf h J) ∧
      C.gen V - V.degree • C.gen T = C.v γ.val + (C.gen A - V.degree • C.gen T) := by
  intro T C
  let a := genericPoint V.Y
  let x := V.Y.fromSpecResidueField a
  let η := genericPoint (Spec (V.Y.residueField a))
  obtain ⟨v,hv,w,s⟩ := target_point V r
  obtain ⟨A,g,h,z,eg,eh,_,ph,ez,ev,hz,_,hd,ch⟩ := resolve_section V T x v w η
    (Scheme.fromSpecResidueField_apply _ _)
  have hc : Corrected.codim A = Corrected.codim V := by unfold Corrected.codim; rw [hd]
  have ca : PC A V := ch []
  obtain ⟨γ,e⟩ := chain_difference (Y := V) (Z := A) (Cotangent.models p) rfl hc
    (.symm _ _ ca)
  refine ⟨A,h,γ,eh,ph,?_,ca,hc,?_,?_⟩
  · rw [← hz,← Scheme.Hom.comp_apply,ev]
    exact hv η
  · intro h1
    have := s h1
    exact graph_blowup A T h eh v z η (hv η) hz ev
  · change C.gen V - C.gen A = C.v γ.val at e
    rw [← e]
    abel

#print axioms birational_blowup
#print axioms two_models
#print axioms model_difference
#check @model_difference
end H4.LM.Corrected.Pencil.Deformation
end
