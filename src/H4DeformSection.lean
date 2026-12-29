import H4DeformCenter

/-! # Resolving a generic section over the specified base -/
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

theorem lift_generic [IsIntegral Y] (g : Y ⟶ X) (W : X.Opens) [IsIso (g ∣_ W)]
    (x : Spec (.of K) ⟶ X) (hx : ∀ t, x t ∈ W)
    (η : Spec (.of K)) [IsIntegral X] (he : x η = genericPoint X) :
    ∃ z : Spec (.of K) ⟶ Y, z ≫ₘ g = x ∧ z η = genericPoint Y := by
  have sub : Set.range x ⊆ Set.range W.ι := by
    rintro _ ⟨t,rfl⟩; exact ⟨⟨_,hx t⟩,rfl⟩
  let a := IsOpenImmersion.lift W.ι x sub
  let z := a ≫ₘ inv (g ∣_ W) ≫ₘ (g ⁻¹ᵁ W).ι
  have e : z ≫ₘ g = x := by
    unfold z a
    rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc,
      IsOpenImmersion.lift_fac]
  refine ⟨z,e,?_⟩
  have h : g (z η) = genericPoint X := by rw [← Scheme.Hom.comp_apply,e,he]
  have h' : g (genericPoint Y) = genericPoint X :=
    (((genericPoint_specializes (z η)).map g.continuous).antisymm
      (by rw [h]; exact genericPoint_specializes _)).eq.trans h
  exact (iso_preimage g W _ (he ▸ hx η)).unique h h'

theorem generic_factor [IsIntegral X] {Z : Scheme.{0}} (i : Y ⟶ Z) [IsClosedImmersion i]
    (g : X ⟶ Z) (z : Spec (.of K) ⟶ X) (η : Spec (.of K)) (hz : z η = genericPoint X)
    (v : Spec (.of K) ⟶ Y) (e : z ≫ₘ g = v ≫ₘ i) :
    ∃ h : X ⟶ Y, h ≫ₘ i = g ∧ z ≫ₘ h = v := by
  have hr : Set.range g ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    refine ((genericPoint_specializes x).map g.continuous).mem_closed
      i.isClosedEmbedding.isClosed_range ?_
    exact ⟨v η,by rw [← hz,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,e]⟩
  have hw := ker_le_range i g hr
  refine ⟨_,IsClosedImmersion.lift_fac i g hw,?_⟩
  rw [← cancel_mono i,Category.assoc,IsClosedImmersion.lift_fac,e]

theorem relative_center (V T : Source p) (x : Spec (.of K) ⟶ V.Y) [SurjectiveOnStalks x]
    (v : Spec (.of K) ⟶ T.Y) (hv : v ≫ₘ T.f = x ≫ₘ V.f) :
    ∃ I : V.Y.IdealSheafData, (∀ t, x t ∉ I.support) ∧
      ∀ {Y : Scheme.{0}} [IsIntegral Y] (g : Y ⟶ V.Y),
      IsLocallyGeneratedByNonZeroDivisor (I.comap g) →
      ∀ z : Spec (.of K) ⟶ Y, z ≫ₘ g = x → ∀ η, z η = genericPoint Y →
      ∃ h : Y ⟶ T.Y, h ≫ₘ T.f = g ≫ₘ V.f ∧ z ≫ₘ h = v := by
  obtain ⟨n,j,hj,e⟩ := T.qp
  have := properProjectiveMap k n
  have w : (v ≫ₘ j) ≫ₘ projectiveMap k n = x ≫ₘ V.f ≫ₘ p := by
    rw [Category.assoc,e,← Category.assoc,hv,Category.assoc]
  obtain ⟨I,off,hw⟩ := projective_center _ V.qp x _ w
  refine ⟨I,off,?_⟩
  intro Y _ g hg z hz η hη
  obtain ⟨u,hu,he,-⟩ := hw g hg
  let i := pullback.lift T.f j e.symm
  let a := pullback.fst p (projectiveMap k n)
  let b := pullback.snd p (projectiveMap k n)
  have ia : i ≫ₘ a = T.f := pullback.lift_fst ..
  have ib : i ≫ₘ b = j := pullback.lift_snd ..
  have : IsProper (i ≫ₘ a) := by rw [ia]; infer_instance
  have : IsImmersion (i ≫ₘ b) := by rw [ib]; infer_instance
  have := IsProper.of_comp i a
  have := IsImmersion.of_comp i b
  have := IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range
  let r := pullback.lift (g ≫ₘ V.f) u (by rw [Category.assoc,hu])
  have ra : r ≫ₘ a = g ≫ₘ V.f := pullback.lift_fst ..
  have rb : r ≫ₘ b = u := pullback.lift_snd ..
  have er : z ≫ₘ r = v ≫ₘ i := by
    apply pullback.hom_ext
    · change _ ≫ₘ a = _ ≫ₘ a
      rw [Category.assoc,ra,Category.assoc,ia,← Category.assoc,hz,hv]
    · change _ ≫ₘ b = _ ≫ₘ b
      rw [Category.assoc,rb,Category.assoc,ib,he z hz]
  obtain ⟨h,hi,hv'⟩ := generic_factor i r z η hη v er
  exact ⟨h,by rw [← ia,← Category.assoc,hi,ra],hv'⟩

#print axioms lift_generic
#print axioms generic_factor
#print axioms relative_center
end H4.LM.Corrected.Pencil.Deformation
end
