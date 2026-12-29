import H4A5Moments
import H4A5Immersion

/-! # A5　法完全列の Whitney 公式を一回の切断に帰着する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

section
variable {W : Source p} (c : Component p W)

omit [IsIntegral P] in
theorem exists_cut_map :
    ∃ r : (M c.D).1.space.Y ⟶ (M W).1.space.Y, IsClosedImmersion r ∧
      r ≫ₘ (M W).1.space.f = (M c.D).1.space.f ≫ₘ c.i ∧
      ClosedLift.Induced c.i (M W).1 (M c.D).1 r ∧
      Nonempty (Frames.FrameChange (frames (M c.D).1.hyperplane)
        (frames ((M W).1.hyperplane.pull r))) := by
  have := c.closed
  exact ClosedLift.embedding c.i (by rw [← Category.assoc,c.overBase]) (M W).1 (M c.D).1

def cutMap := (exists_cut_map M c).choose
instance cutMap_closed : IsClosedImmersion (cutMap M c) := (exists_cut_map M c).choose_spec.1

omit [IsIntegral P] in
theorem cutMap_induced : ClosedLift.Induced c.i (M W).1 (M c.D).1 (cutMap M c) :=
  (exists_cut_map M c).choose_spec.2.2.1

end

/-- 任意の素サイクルの上で、閉部分の射影束を一回の切断として計算する等式。
切断に使う直線は O(1) と法直線の引き戻しのテンソル積。 -/
def SingleCut : Prop :=
  ∀ {W : Source p} {l : Line W.Y} (c : Component p W), Normal l c →
    letI := source_noetherian p W
    letI := source_noetherian p c.D
    ∀ y : c.D.Y,
      closedPush (cutMap M c) 8 (pullB (M c.D).1.space 8 (prime 8 y)) =
      c₁ (M W).1.space 8 ((M W).1.hyperplane.tensor (l.pull (M W).1.space.f))
        (pullB (M W).1.space 8 (prime 8 (c.i y)))

omit [IsIntegral P] in
theorem moments_of_cut (h : SingleCut M) : MomentSection M := by
  intro W l c hc j _ y
  have := c.closed
  have := source_noetherian p W
  have := source_noetherian p c.D
  let A := (M W).1
  let B := (M c.D).1
  have := source_noetherian _ A.space
  let ma := (projections W).source A.space
  let mb := (projections c.D).source B.space
  let d := W.dim + j
  let u := c₁ A.space 8 A.hyperplane
  let v := c₁ A.space 8 (l.pull A.space.f)
  let r := cutMap M c
  let z := prime 8 (c.i y)
  let D := properPush A.space.f (proper_criterion A.space ma.norm ma.curve) 8
  have cut : closedPush r 8 (pullB B.space 8 (prime 8 y)) =
      (u + v) (pullB A.space 8 z) := by
    have eq : c₁ A.space 8 (A.hyperplane.tensor (l.pull A.space.f)) = u + v :=
      first_tensor A.hyperplane A.space.qp 8 _
    exact (h c hc y).trans (DFunLike.congr_fun eq _)
  have move : pullB A.space 8 (c₁ W 8 l z) = v (pullB A.space 8 z) :=
    pull_line A.space W.qp l z
  have e : c.D.dim + (j+1) = d := by
    unfold d
    have := c.codim
    omega
  have f : W.dim + (j+1) = d+1 := by unfold d; omega
  change closedPush c.i 8 (moment B.space mb B.hyperplane (c.D.dim + (j+1)) (prime 8 y)) =
    D ((u ^ (W.dim + (j+1))) (pullB A.space 8 z)) + D ((u ^ d) (pullB A.space 8 (c₁ W 8 l z)))
  rw [e,f,move]
  have ht := (exists_cut_map M c).choose_spec.2
  refine (push_power (W:=W) (Y:=c.D) c.i c.overBase A.space B.space
    A.hyperplane B.hyperplane r ht.1 ht.2.2 ma mb d (pullB B.space 8 (prime 8 y))).trans ?_
  rw [cut,AddMonoidHom.add_apply,map_add,map_add,pow_succ]
  rfl

theorem whitney_of_cut [QuasiCompact p] [CompactSpace P] (h : SingleCut (models p)) :
    Whitney (chernData (models p)) :=
  whitney_of_source _ (source_of_moments _ (moments_of_cut _ h))

theorem closed_of_cut [QuasiCompact p] [CompactSpace P] (h : SingleCut (models p))
    (W : Source p) (ls : List (Line W.Y)) :
    let D := chernData (models p)
    send D W (Work.T06.act W ls (fundamental D W)) ∈ (corrected D.terms).M
      (Corrected.codim W + ls.length) :=
  closed_of_moments (moments_of_cut _ h) W ls

#print axioms cutMap
#print axioms whitney_of_cut
#print axioms closed_of_cut
end H4.Stacks433.A5
end
