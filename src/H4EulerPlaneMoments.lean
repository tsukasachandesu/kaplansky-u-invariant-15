import H4EulerPlaneSpan
import H4EulerPolarSpace
import H4FlagPlaneProduct

/-! # 通常の Gr の各段で既選列の射影閉包のモーメントを計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.LM H4.Work.T04.Hyperplane H4.Work.T05 H4.Work.T06
open H4.Stacks433.Two.Six.Local
namespace H4.Stacks433.EulerGeometry.Grass
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace Slice
local infixr:80 " ≫ₘ " => CategoryStruct.comp
open H4.LM.Truncated
variable {i : I} (a : Level i.val) [Smooth (ground a)] (q : QuasiProjective (ground a))

abbrev domain := Polar.ambient q i.val
abbrev line := Work.T04.asLine (bundle (fst a))

instance domain_sm : Smooth (domain a q).f := (Polar.ambient_charts (sq a)).smooth
instance domain_gi : GeometricallyIntegral (domain a q).f := integral_snd a
abbrev hyperOp := c₁ (domain a q) 0 (line a)

theorem normalized (t : ℕ) (x : CH a.X 0) :
    sendAt 0 (domain a q) ((hyperOp a q ^ t) (pullB (domain a q) 0 x)) =
      if t = i.val then x else 0 := by
  have : AlgebraicGeometry.IsNoetherian (projSpace a) := source_noetherian _ (domain a q)
  have : AlgebraicGeometry.IsNoetherian (domain a q).Y := source_noetherian _ (domain a q)
  by_cases h : t ≤ i.val
  · exact (Polar.ambient_charts (sq a)).projection (domain a q).qp 0 t h x
  have e := Work.FlagProbe.Plane.pulled_excess ℚ (domain a q).qp (fst a) t
    (Nat.lt_of_not_ge h) (pullB (domain a q) 0 x)
  rw [Work.T05.OnFiber.Compactification.bundle_pull,Category.comp_id] at e
  rw [if_neg (by omega : t ≠ i.val),hyperOp,c₁,line,Work.T04.first_asLine,e,map_zero]

variable (e : projSpace a ⟶ (family a).closure) [IsClosedImmersion e]
    (ep : e ≫ₘ (family a).projective = snd a)
    (tr : ((family a).O1.pull e).FrameChange (bundle (fst a)))

include ep tr in
theorem hyper_push (w : CH (projSpace a) 0) :
    H (family a) (projective_qp a q) (closedPush e 0 w) =
      closedPush e 0 (hyperOp a q w) := by
  let B := (family a).source (projective_qp a q)
  have : AlgebraicGeometry.IsNoetherian B.Y := source_noetherian _ B
  have : AlgebraicGeometry.IsNoetherian (domain a q).Y := source_noetherian _ (domain a q)
  have : AlgebraicGeometry.IsNoetherian (family a).closure := source_noetherian _ B
  have : AlgebraicGeometry.IsNoetherian (projSpace a) := source_noetherian _ (domain a q)
  have qp : QuasiProjective (e ≫ₘ (family a).projective ≫ₘ ground a) := by
    rw [← Category.assoc,ep]; exact (domain a q).qp
  have hc : Work.T04.first ((family a).O1.pull e) 0 qp = hyperOp a q := by
    rw [frame_first qp 0 tr,hyperOp,c₁,line,Work.T04.first_asLine]
    apply ext_prime
    intro x
    exact (Work.T04.first_prime qp _ 0 x).trans (Work.T04.first_prime (domain a q).qp _ 0 x).symm
  change Work.T06.first (Work.T04.asLine (family a).O1) B.qp 0 _ = _
  rw [Work.T04.first_asLine,← hc]
  exact (Work.T04.first_closedPush B.qp (family a).O1 0 e qp w).symm

include ep tr in
theorem span_moments (t : ℕ) (x : CH a.X 0) :
    down (family a) (projective_qp a q) ((H (family a) (projective_qp a q) ^ t)
      (closedPush e 0 (pullB (domain a q) 0 x))) = if t = i.val then x else 0 := by
  let B := (family a).source (projective_qp a q)
  have : AlgebraicGeometry.IsNoetherian B.Y := source_noetherian _ B
  have : AlgebraicGeometry.IsNoetherian (domain a q).Y := source_noetherian _ (domain a q)
  have : AlgebraicGeometry.IsNoetherian (family a).closure := source_noetherian _ B
  have : AlgebraicGeometry.IsNoetherian (projSpace a) := source_noetherian _ (domain a q)
  have push (j : ℕ) (w : CH (projSpace a) 0) :
      (H (family a) (projective_qp a q) ^ j) (closedPush e 0 w) =
      closedPush e 0 ((hyperOp a q ^ j) w) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ']
      change H (family a) (projective_qp a q)
        ((H (family a) (projective_qp a q) ^ j) (closedPush e 0 w)) = _
      rw [ih]
      exact hyper_push a q e ep tr _
  have ee : e ≫ₘ B.f = (domain a q).f := ep
  have eq : properPush (e ≫ₘ B.f)
      ((divisorCriterion_closed e).comp e B.f (Work.T03.descend _ B)) 0 =
      sendAt 0 (domain a q) := by simp only [ee,sendAt]
  rw [properPush_comp e B.f (divisorCriterion_closed e) (Work.T03.descend _ B),
    properPush_eq_closedPush e 0] at eq
  rw [push,← normalized a q t x,← eq]
  rfl

#print axioms span_moments

end Slice
end H4.Stacks433.EulerGeometry.Grass
end
