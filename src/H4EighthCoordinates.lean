import H4EighthCuts
import H4EighthHomogeneous
import H4EighthRelative
import H4FlagPlaneProduct

/-! # 座標表示から六段の面と無限遠の切断を得る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM (projectiveSpace projectiveMap)
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Flag
open H4.Work.T04.Hyperplane
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace H4.Work.FlagProbe.Plane
variable {k : Type} [Field k] {B : Scheme.{0}} (f : B ⟶ Spec (.of k)) (d : ℕ)

abbrev ambient := pullback (projectiveMap k (d+1)) f
abbrev coordMap := pullback.fst (projectiveMap k (d+1)) f
abbrev baseMap := pullback.snd (projectiveMap k (d+1)) f
abbrev wall := pullback.fst (coordMap f d) (incl k d)

theorem wall_square :
    IsPullback (pullback.snd (coordMap f d) (incl k d)) (wall f d ≫ₘ baseMap f d)
      (projectiveMap k d) f := by
  have h := (IsPullback.of_hasPullback (coordMap f d) (incl k d)).flip.paste_vert
    (IsPullback.of_hasPullback (projectiveMap k (d+1)) f)
  rw [over_base] at h
  exact h

theorem wall_gi : GeometricallyIntegral (wall f d ≫ₘ baseMap f d) :=
  MorphismProperty.of_isPullback (wall_square f d) inferInstance

def wallPoint (x : B) : ambient f d := by
  have := wall_gi f d
  exact wall f d (liftPoint (wall f d ≫ₘ baseMap f d) x)

/-- 隣り合う面を同じ相対射影空間の全体と座標超平面で表示する。 -/
def FaceChart {X : Scheme.{0}} (L : Frames X) (upper lower : B → X) : Prop :=
  ∃ e : ambient f d ⟶ X, IsClosedImmersion e ∧
    Nonempty (Frames.FrameChange (L.pull e) (bundle (coordMap f d))) ∧
    ∀ x, e (liftPoint (baseMap f d) x) = upper x ∧ e (wallPoint f d x) = lower x

theorem FaceChart.cut [IsIntegral B] [AlgebraicGeometry.IsNoetherian B]
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] {L : Frames X} {upper lower : B → X}
    (h : FaceChart f d L upper lower) (x : B) :
    L.firstPrime 0 (upper x) = prime 0 (lower x) := by
  obtain ⟨e,he,⟨tr⟩,pts⟩ := h
  have := wall_gi f d
  have : Flat (wall f d ≫ₘ baseMap f d) :=
    MorphismProperty.of_isPullback (wall_square f d) inferInstance
  have : AlgebraicGeometry.IsNoetherian (ambient f d) :=
    Hironaka.isNoetherian_of_locallyOfFiniteType (baseMap f d)
  have : AlgebraicGeometry.IsNoetherian (pullback (coordMap f d) (incl k d)) :=
    Hironaka.isNoetherian_of_locallyOfFiniteType (wall f d)
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (wall f d ≫ₘ baseMap f d)
  have a := relative_cut (wall f d) (coordMap f d) (IsPullback.of_hasPullback _ _)
    (baseMap f d) x (IsPullback.of_hasPullback _ _)
  rw [← (pts x).1,← (pts x).2,← L.closedPush_firstPrime e 0,
    ← Frames.firstPrime_invariant _ tr 0,a]
  exact closedPush_single _ _ _ _

#print axioms FaceChart.cut
end H4.Work.FlagProbe.Plane

open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Low H4.LM.Corrected H4.LM.IAS H4.Work.FlagProbe
open Compactification (projective)

def FaceCharts : Prop :=
  ∀ (i : I) (hi : i.val < 6) (d : ℕ), d < i.val →
    Plane.FaceChart (Compactification.field i (stage i.val hi.le)) d
      (Compactification.O1 (i:=i) (stage i.val hi.le))
      (fun x => Compactification.Faces.point (i:=i) (stage i.val hi.le) x (d+1))
      (fun x => Compactification.Faces.point (i:=i) (stage i.val hi.le) x d)

theorem face_steps (h : FaceCharts) : FaceSteps := by
  intro i hi x d hd
  exact Plane.FaceChart.cut _ _ (h i hi d hd) x

def InfinityCharts : Prop :=
  ∀ (i : I) (hi : i.val < 6) {D : Scheme.{0}} [IsIntegral D]
    (r : D ⟶ (stage i.val hi.le).Y) [IsClosedImmersion r],
    HomogeneousFiber (i:=i) (stage i.val hi.le) r

theorem infinity_steps (h : InfinityCharts) : InfinitySteps := by
  intro i hi D _ r _
  let z := stage i.val hi.le
  have : Flat (projective (i:=i) z) := Compactification.Chart.flat (i:=i) z hi
  have : GeometricallyIntegral (projective (i:=i) z) := Compactification.Chart.integral (i:=i) z hi
  exact steps_of_plane (i:=i) z hi r (plane_of_homogeneous (i:=i) z hi r (h i hi r))

#print axioms face_steps
#print axioms infinity_steps
end H4.Work.T05.OnFiber.Projective
end
