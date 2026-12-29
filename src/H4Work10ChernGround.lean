import H4Work10ChernCoordinates
import H4Work17EndpointModel
import H4SurfaceHyperplane

/-! # 一つの基礎模型から全ての分裂体上の試験空間と直線を作る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.ProjectiveBaseChange H4.LM.Truncated H4.Work.T06
namespace H4.Work.T10.Family
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
attribute [local instance] noethStage stageIntegral rootsChar

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)

/-- Plücker 座標を一度だけ選び、その超平面直線を各分裂体へ移す。 -/
def groundHyperplane : H4.Generic.Cycles.Frames Gr.ground := by
  classical
  let : Nonempty Gr.Index := ⟨finSumFinEquiv⟩
  have hn := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=Gr.Index)).ne'
  let c := Fintype.equivFinOfCardEq hn.choose_spec
  exact T04.Hyperplane.bundle (T05.Plucker.morphism c Gr.groundMap Gr.groundPlane)

def splitHyperplane (m : ℤ) := T04.first (groundHyperplane.pull (toGround f)) m
  (T17.model_qp ((inclusion f).comp f))

theorem splitRes_hyperplane (m : ℤ) (x : CH (splitModel f) m) :
    splitRes f σ m (splitHyperplane f m x) =
      splitHyperplane (σ.comp f) m (splitRes f σ m x) := by
  have e : (groundHyperplane.pull (toGround f)).pull (across f σ) =
      groundHyperplane.pull (toGround (σ.comp f)) := by
    change groundHyperplane.pull (across f σ ≫ₛ toGround f) = _
    rw [across_ground]
  unfold splitHyperplane
  rw [← e]
  exact field_first (lift_square f σ).choose_spec.choose_spec.2.1 _ _ _ m x

theorem qp_field {X Y : Scheme.{0}} {p : X ⟶ Spec (.of F)} {t : Y ⟶ Spec (.of E)}
    {u : Y ⟶ X} {τ : F →+* E} (sq : IsPullback u t p (Spec.map (CommRingCat.ofHom τ)))
    (q : QuasiProjective p) : QuasiProjective t := by
  obtain ⟨n,i,hi,e⟩ := q
  have outer : IsPullback u t (i ≫ₛ projectiveMap F n) (Spec.map (CommRingCat.ofHom τ)) := by
    rw [e]; exact sq
  have bot : IsPullback (projectiveSpaceBaseChangeMap τ n) (projectiveMap E n)
      (projectiveMap F n) (Spec.map (CommRingCat.ofHom τ)) :=
    isPullback_projectiveSpaceOfDim τ n
  obtain ⟨j,pb,he⟩ : ∃ j, IsPullback u j i (projectiveSpaceBaseChangeMap τ n) ∧
      j ≫ₛ projectiveMap E n = t := ⟨_,outer.of_bot' bot,bot.lift_snd _ _ _⟩
  exact ⟨n,j,MorphismProperty.of_isPullback pb hi,he⟩

variable (W : Source Gr.groundMap) [Smooth W.f] [GeometricallyIntegral W.f]

/-- 射影束の全空間に用いる。基礎模型上の一つの Source から構成。 -/
def splitBundle : Source (splitProj f) where
  Y := pullback W.f (toGround f)
  f := pullback.snd _ _
  integral := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian
    (pullback.snd W.f (toGround f))
  qp := qp_field ((IsPullback.of_hasPullback W.f (toGround f)).paste_vert
    (IsPullback.of_hasPullback (toBase ((inclusion f).comp f)) Gr.groundMap).flip) W.qp

instance splitBundle_smooth : Smooth (splitBundle f W).f :=
  inferInstanceAs (Smooth (pullback.snd W.f (toGround f)))
instance splitBundle_gi : GeometricallyIntegral (splitBundle f W).f :=
  inferInstanceAs (GeometricallyIntegral (pullback.snd W.f (toGround f)))

abbrev splitBundleMap : (splitBundle f W).Y ⟶ W.Y := pullback.fst W.f (toGround f)

theorem splitBundle_square :
    IsPullback (splitBundleMap f W) (splitBundle f W).f W.f (toGround f) :=
  IsPullback.of_hasPullback _ _

/-- 任意の体上のアフィン開は基礎模型上で一度与えればよい。 -/
theorem splitBundle_chart (c : ChartFive W) : ChartFive (splitBundle f W) := by
  intro k _ x
  obtain ⟨j,hj⟩ := c k (x ≫ₛ toGround f)
  have sq := (IsPullback.of_hasPullback x (splitBundle f W).f).flip.paste_horiz
    (splitBundle_square f W)
  exact ⟨j ≫ₛ sq.flip.isoPullback.inv,inferInstance⟩

open H4.LM.Corrected (codim)

variable (terms : ∀ {L : Type} [Field L] (g : K₀ →+* L), Terms (proj g))
    (D : ∀ {L : Type} [Field L] (g : K₀ →+* L), IntegralBasis (splitModel g))

/-- D5 の源の所属から次数 2 の実際の像を作り、比較対象を固定する。 -/
def restrictTwo
    (mem : ∀ a : Source (proj f), codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll (baseRes f σ 8) ((corrected (terms f)).gen a) ∈
        (corrected (terms (σ.comp f))).M (codim a))
    (x : M₂ @terms f) : M₂ @terms (σ.comp f) :=
  (identify (terms (σ.comp f))).symm
    (baseChange @terms (terms (σ.comp f)) (baseRes f σ 8) mem x)

theorem coordinates_from_ground
    (h : Line W.Y) (chart : ChartFive W)
    {U : Op (splitModel f)} {V : Op (splitModel (σ.comp f))}
    (src : EulerSix (splitBundle f W) (h.pull (splitBundleMap f W)) U)
    (tgt : EulerSix (splitBundle (σ.comp f) W) (h.pull (splitBundleMap (σ.comp f) W)) V)
    (desc : DivisorCriterion (splitBundle (σ.comp f) W).f)
    (flags : ∀ x, FiberFlag (splitBundle (σ.comp f) W)
      (h.pull (splitBundleMap (σ.comp f) W)) 5 (Flag.liftPoint (splitBundle (σ.comp f) W).f x))
    (hb : normalized (D f) (quotientChern U) (prime 0 (genericPoint (splitModel f))))
    (hd : normalized (D (σ.comp f)) (quotientChern V)
      (prime 0 (genericPoint (splitModel (σ.comp f)))))
    (mem : ∀ a : Source (proj f), codim a = 2 ∨ codim a = 5 ∨ codim a = 8 →
      restrictAll (baseRes f σ 8) ((corrected (terms f)).gen a) ∈
        (corrected (terms (σ.comp f))).M (codim a))
    (x : M₂ @terms f) :
    coordinates (σ.comp f) @terms @D (restrictTwo f σ @terms mem x) =
      coordinates f @terms @D x := by
  exact congrArg decode (after_field f σ (splitBundle f W) (splitBundle (σ.comp f) W)
    (splitBundle_square f W) (splitBundle_square (σ.comp f) W) h src tgt desc
    (splitBundle_chart (σ.comp f) W chart) flags @D hb hd x.val)

#print axioms coordinates_from_ground
#print axioms splitRes_hyperplane
#print axioms splitBundle
end H4.Work.T10.Family
end
