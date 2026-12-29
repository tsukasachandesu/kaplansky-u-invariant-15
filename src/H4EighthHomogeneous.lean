import H4EighthFiberPlane

/-! # 一般ファイバーの斉次座標で最初の切断も計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM (projectiveSpace projectiveMap)
open H4.Work.T04.Hyperplane H4.Work.FlagProbe
open Compactification (projective whole X0)
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)
  {D : Scheme.{0}} [IsIntegral D] (r : D ⟶ z.Y) [IsClosedImmersion r]

abbrev lastSection (K : Type) [Field K] :=
  sectionAt (𝟙 (projectiveSpace K 6)) (Fin.last 6)

variable (g : projectiveSpace D.functionField 6 ⟶ Compactification.closure z)
  (sq : IsPullback g (projectiveMap D.functionField 6) (projective z) (H4.Generic.eta D ≫ₘ r))
  [Flat (projective z)] [LocallyOfFinitePresentation (projective z)]
  [GeometricallyIntegral (projective z)]

include sq
omit [IsClosedImmersion r] in
theorem generic_whole :
    g (Plane.eta D.functionField 6) = whole z hi (r (genericPoint D)) := by
  rw [whole_lift]
  let x := r (genericPoint D)
  let y := liftPoint (projective z) x
  let t := projectiveMap D.functionField 6 (Plane.eta D.functionField 6)
  have ht : (H4.Generic.eta D ≫ₘ r) t = x := by
    have e : t = IsLocalRing.closedPoint D.functionField :=
      Subsingleton.elim (α := PrimeSpectrum D.functionField) _ _
    rw [Scheme.Hom.comp_apply,e]
    exact congrArg r Scheme.fromSpecStalk_closedPoint
  refine (Specializes.antisymm ?_ ?_).eq.symm
  · apply (le_lift _ _ _).mpr
    rw [← Scheme.Hom.comp_apply,sq.w]
    exact ht.le
  · obtain ⟨v,hv,_⟩ := Scheme.exists_preimage_of_isPullback sq y t
      ((projection (projective z) x).trans ht.symm)
    change y ≤ _
    rw [← hv]
    exact (genericPoint_specializes v).map g.continuous

theorem simple_of_coordinate (y : H4.Generic.Cycles.fiber r (p z))
    (point : g (Plane.edge D.functionField 5) = atGeneric z r y)
    (eqn : Associated (((X0 z).pull g).eqn (Plane.edge D.functionField 5))
      ((lastSection D.functionField).eqn (Plane.edge D.functionField 5))) :
    SimpleAt z hi r y := by
  have : IsPreimmersion g := MorphismProperty.of_isPullback sq.flip inferInstance
  unfold SimpleAt
  rw [← point,← generic_whole z hi r g sq]
  intro h
  rw [← open_colength g (genericPoint_specializes (Plane.edge D.functionField 5))]
  rw [Frames.Section.pull_eqn] at eqn
  have m := Plane.multiplicity D.functionField (n:=5) (lastSection D.functionField)
    (fun x => ⟨idx _ x,le_rfl,rfl⟩)
  unfold colength at m ⊢
  rw [Ideal.span_singleton_eq_span_singleton.mpr eqn]
  exact m

omit sq in
/-- 同じ斉次座標の P⁶ と P⁵ を使う。基底上の可換性は P⁶ 側だけでよい。 -/
def HomogeneousFiber : Prop :=
  ∃ g : projectiveSpace D.functionField 6 ⟶ Compactification.closure z,
    IsPullback g (projectiveMap D.functionField 6) (projective z) (H4.Generic.eta D ≫ₘ r) ∧
    ∃ e : projectiveSpace D.functionField 5 ≅ H4.Generic.Cycles.fiber r (p z),
      Plane.incl D.functionField 5 ≫ₘ g = e.hom ≫ₘ incl r (p z) ≫ₘ toClosure z r ∧
      Nonempty (Frames.FrameChange ((fiberLine z r).pull e.hom)
        (bundle (𝟙 (projectiveSpace D.functionField 5)))) ∧
      Associated (((X0 z).pull g).eqn (Plane.edge D.functionField 5))
        ((lastSection D.functionField).eqn (Plane.edge D.functionField 5))

omit sq in
theorem plane_of_homogeneous (h : HomogeneousFiber z r) : FiberPlane z hi r := by
  obtain ⟨v,pb,e,eq,frames,coord⟩ := h
  refine ⟨e,?_,frames,simple_of_coordinate z hi r v pb _ ?_ coord⟩
  · let b := H4.Generic.eta D ≫ₘ r
    have snd : incl r (p z) ≫ₘ jD z r = pullback.snd b (p z) := by
      open H4.Generic in
        simp [b,jD,H4.Generic.Cycles.incl,slice,pullback.map]
    have base : (incl r (p z) ≫ₘ toClosure z r) ≫ₘ projective z = fiberBase z r ≫ₘ b := by
      rw [toClosure,← Category.assoc (incl r (p z)) (jD z r) (edge z),snd,Category.assoc]
      exact pullback.condition.symm
    apply (cancel_mono b).mp
    rw [Category.assoc,← base,← Category.assoc,← eq,Category.assoc,pb.w,← Category.assoc,
      Plane.over_base]
  · exact congrArg (fun f : projectiveSpace D.functionField 5 ⟶ Compactification.closure z =>
      f (Plane.eta D.functionField 5)) eq

#print axioms generic_whole
#print axioms simple_of_coordinate
#print axioms plane_of_homogeneous
end H4.Work.T05.OnFiber.Projective
end
