import H4Work06ToddSquare
import H4ProjectiveBaseChange

/-! # 基礎体の異なる引き戻しでも補正群の源が得られる -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.ProjectiveBaseChange
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
variable {φ : k →+* K} {s : P ⟶ Spec (.of k)} {t : V ⟶ Spec (.of K)}
    (A : Source s) (j : V ⟶ P)
    (w : j ≫ₘ s = t ≫ₘ Spec.map (CommRingCat.ofHom φ)) (u : QuasiProjective t)

include w u in
theorem qp :
    QuasiProjective (pullback.snd A.f j ≫ₘ t) := by
  obtain ⟨n,i,hi,eq⟩ := A.projective
  let a := projectiveMap k n
  let b := projectiveMap K n
  let c := projectiveSpaceBaseChangeMap φ n
  have base : IsPullback c b a (Spec.map (CommRingCat.ofHom φ)) :=
    isPullback_projectiveSpaceOfDim φ n
  have outer : IsPullback (pullback.snd t b ≫ₘ c) (pullback.fst t b) a (j ≫ₘ s) := by
    rw [w]
    exact (IsPullback.of_hasPullback t b).flip.paste_horiz base
  obtain ⟨e,he⟩ : ∃ e, IsPullback e (pullback.fst t b) (pullback.fst s a) j :=
    ⟨_,outer.of_right' (IsPullback.of_hasPullback s a).flip⟩
  have h : IsPullback (pullback.fst A.f j) (pullback.snd A.f j)
      (i ≫ₘ pullback.fst s a) j := by rw [show _ = A.f from eq]; exact .of_hasPullback _ _
  obtain ⟨g,hg,hf⟩ : ∃ g, IsPullback (pullback.fst A.f j) g i e ∧
      g ≫ₘ pullback.fst t b = pullback.snd A.f j :=
    ⟨_,h.of_bot' he,he.lift_snd _ _ _⟩
  have : IsClosedImmersion g := MorphismProperty.of_isPullback hg hi
  obtain ⟨m,v,hv,ev⟩ := projectiveAmbient_of_qp _ u n
  exact ⟨m,g ≫ₘ v,inferInstance,by rw [Category.assoc,ev,← Category.assoc,hf]⟩

variable [IsIntegral V] [Smooth t] [QuasiCompact t] [Smooth A.f] [GeometricallyIntegral A.f]

def bundle (w : j ≫ₘ s = t ≫ₘ Spec.map (CommRingCat.ofHom φ)) (u : QuasiProjective t) :
    Source t where
  Y := pullback A.f j
  f := pullback.snd _ _
  integral := by
    have := LocallyOfFiniteType.isLocallyNoetherian t
    exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (pullback.snd A.f j)
  qp := qp A j w u

instance : Smooth (bundle A j w u).f := inferInstanceAs (Smooth (pullback.snd A.f j))
instance : GeometricallyIntegral (bundle A j w u).f :=
  inferInstanceAs (GeometricallyIntegral (pullback.snd A.f j))

abbrev top : (bundle A j w u).Y ⟶ A.Y := pullback.fst A.f j

theorem sq : IsPullback (top A j w u) (bundle A j w u).f A.f j := .of_hasPullback _ _

#print axioms bundle
#print axioms sq

end H4.Stacks433.EulerGeometry.Spread
end
