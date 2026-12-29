import H4A7TopTransfer
import H4EulerChange
import H4EulerSeries

/-!
# A7　任意の滑らかな源とのファイバー積で相対接束の作用を構成する

両方の接束で同じ二点の超平面束の差を使う。任意の次数で Segre 作用の
等式を示し、六次までの Whitney 公式と基本類上の比較を取り出す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)
    (B : Source p) (W : Source p)
    (l : Line B.Y) {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

theorem target_push {X Y : Source p} (g : Y.Y ⟶ X.Y) [IsProper g] (e : (g ≫ₘ X.f) = Y.f)
    (desc : DivisorCriterion g) (i : ℕ) (z : CH Y.Y 8) :
    properPush g desc 8 (A7.targetMoment M Y i z) =
      A7.targetMoment M X i (properPush g desc 8 z) := by
  let n := (Order.height (genericPoint P)).toNat + i
  have h := moved_push (W:=X) (Y:=Y) g e (M X).2.space projections (M X).2.hyperplane n desc z
  rw [A7.target_moved M g e n] at h
  exact h

/-- 全次数の Segre 作用の等式。両辺の相対方向が同じ射影束で計算できる。 -/
theorem projective_square :
    letI := c.smooth
    letI := c.integral
    let Y := totalSpace B W
    whitneySum (A5.sourceMoment M Y) (A7.targetMoment M Y) =
      whitneySum (A7.fromW M B W) (A7.fromB M B W) := by
  have := c.smooth
  have := c.integral
  let Y := totalSpace B W
  let g : Y.Y ⟶ B.Y := (Work.T06.square B W).f
  let f : Y.Y ⟶ W.Y := pullback.fst W.f B.f
  have sq : IsPullback g f B.f W.f := (IsPullback.of_hasPullback W.f B.f).flip
  have eg : (g ≫ₘ B.f) = Y.f := rfl
  have ef : (f ≫ₘ W.f) = Y.f := sq.w.symm
  let q := Y.f ≫ₘ p
  have eq : (f ≫ₘ W.f ≫ₘ p) = q := by rw [← Category.assoc,ef]
  have := source_noetherian p B
  have := source_noetherian p W
  have := source_noetherian p Y
  have : IsProper g := inferInstanceAs (IsProper (Work.T06.square B W).f)
  have : IsProper f := inferInstanceAs (IsProper (pullback.fst W.f B.f))
  let V := overSource (Y:=Y) (W:=W) f ef
  let L := l.pull g
  have cv : Fiber.Charts (W.f ≫ₘ p) f (frames L) r := c.pull_line sq rfl
  have : Smooth f := MorphismProperty.of_isPullback sq inferInstance
  have : GeometricallyIntegral f := cv.integral
  have : Smooth V.f := inferInstanceAs (Smooth f)
  have : GeometricallyIntegral V.f := inferInstanceAs (GeometricallyIntegral f)
  let C := changed (Y:=Y) (W:=W) f ef V
  let v : C.Y ⟶ Y.Y := pullback.snd f f
  have right : IsPullback v C.f f f := (IsPullback.of_hasPullback f f).flip
  have outer : IsPullback (v ≫ₘ g) C.f B.f Y.f := by
    have w := right.paste_horiz sq
    rw [ef] at w
    exact w
  let T := (M Y).2
  let D := (M Y).1
  let E := projectivize (W.f ≫ₘ p) q f Y.qp
  let F := projectivize (B.f ≫ₘ p) q g Y.qp
  let s := series C (difference (L.pull v) (L.pull C.f)) r
  have prod : seg D = whitneySum (seg E) s := seg_product Y.qp eq cv D E right
  have front : seg F = whitneySum (seg T) s := by
    have e := seg_product_over (R:=C) Y eg c F T outer
    rw [Line.pull_comp,Line.pull_comp] at e
    exact e
  have left : A7.fromW M B W = seg E := seg_moved M (W:=W) (Y:=Y) f ef E
  have back : A7.fromB M B W = seg F := seg_moved M (W:=B) (Y:=Y) g eg F
  change whitneySum (seg D) (seg T) = whitneySum (A7.fromW M B W) (A7.fromB M B W)
  rw [prod,left,back,front]
  exact whitney_reorder _ _ _ (series_commute C T.space _ T.hyperplane _ _)

theorem projective_moments :
    letI := c.smooth
    letI := c.integral
    A7.MomentSquare M B := by
  have := c.smooth
  have := c.integral
  intro W n _ _ x
  exact DFunLike.congr_fun (congrFun (projective_square M B W l c) n) _

theorem projective_whitney :
    letI := c.smooth
    letI := c.integral
    BundleWhitney B M projections := by
  have := c.smooth
  have := c.integral
  exact (A7.bundle_iff M B).mpr (projective_moments M B l c)

theorem projective_top :
    letI := c.smooth
    letI := c.integral
    A7.TopTest M B W := by
  have := c.smooth
  have := c.integral
  exact A7.top_of_bundle M B W (projective_whitney M B l c)

/-- 非エタールな源も含めて、相対方向と底の作用を実際に与える。 -/
theorem projective_relative :
    letI := c.smooth
    letI := c.integral
    Relative B (chernData M) W ((projections B).source _) := by
  have := c.smooth
  have := c.integral
  exact Work.T06.relative B M projections (fun U => Work.T03.norm_formula p U.f)
    (Work.T03.curve_degree p) (projective_whitney M B l c) W

#check projective_square
#print axioms projective_square
#print axioms projective_moments
#check projective_whitney
#print axioms projective_whitney
#check projective_top
#print axioms projective_top
#print axioms projective_relative
end H4.Stacks433.EulerGeometry
end
