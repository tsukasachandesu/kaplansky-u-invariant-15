import H4EulerSixChange
import H4Work10DegreePush
import H4SurfaceRestriction

/-!
# 普遍部分束の Segre 作用と整数 Chow 群の制限

通常の Gr から入射束を経由して一般ファイバーに移す。十六の同次座標の
比較は枠の変更を許し、順像と超平面切断はサイクル上で比較する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open H4.LM H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.Two.Universal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Work.T10 H4.LM.BaseChange
open H4.CommonField.Eighth (forget forget_cl)
section

variable {X Y S V : Scheme.{0}}
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsNoetherian V]

omit [AlgebraicGeometry.IsNoetherian Y] in
private theorem pre_pull (i : V ⟶ Y) [Flat i] [IsPreimmersion i] (z : Z Y) :
    pullCycle i z = Low.onOpen i z := Finsupp.ext fun t => pull_pre i z t

/-- 開集合への制限と一般ファイバーへの制限を同時に扱う。 -/
theorem pre_cuts (i : V ⟶ Y) [Flat i] [IsPreimmersion i] : PreservesCut i := by
  intro M z
  rw [pre_pull,pre_pull]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single x n =>
    by_cases h : x ∈ Set.range i
    · obtain ⟨t,rfl⟩ := h
      rw [cut_single,Low.onOpen_single,cut_single,map_zsmul,Work.T04.restrict_frame]
    have zero : Low.onOpen i (M.frameCycle x) = 0 := by
      ext t
      exact M.frameAway (fun c => h (Low.generalization_mem i (x:=t) c.1.le))
    rw [Low.onOpen_outside i h,map_zero,cut_single,map_zsmul,zero,smul_zero]

/-- 幾何的整な平坦射と平坦な前埋め込みを順に引き戻す。
上側の空間で切断が、下側の空間で剰余体次数付きの順像が可換になる。 -/
theorem regular_pre {B : Scheme.{0}} [AlgebraicGeometry.IsNoetherian B]
    (i : S ⟶ B) [Flat i] [IsPreimmersion i]
    (p : B ⟶ X) [Flat p] [GeometricallyIntegral p]
    {f : Y ⟶ X} [IsProper f] {g : V ⟶ S} {u : V ⟶ Y}
    (sq : IsPullback u g f (i ≫ₘ p)) :
    PreservesCut u ∧
    ∀ z : Z Y, pullCycle (i ≫ₘ p) (pushCycle f z) = pushCycle g (pullCycle u z) := by
  let a := pullback.fst f p
  let b := pullback.snd f p
  have right : IsPullback a b f p := .of_hasPullback _ _
  obtain ⟨j,hj,left⟩ : ∃ j, j ≫ₘ a = u ∧ IsPullback j g b i :=
    ⟨_,right.lift_fst _ _ _,sq.of_right' right⟩
  have : AlgebraicGeometry.IsNoetherian (pullback f p) := noeth b
  have : IsPreimmersion j := MorphismProperty.of_isPullback left.flip inferInstance
  have : Flat j := MorphismProperty.of_isPullback left.flip inferInstance
  have : Flat a := MorphismProperty.of_isPullback right.flip inferInstance
  have : GeometricallyIntegral a := MorphismProperty.of_isPullback right.flip inferInstance
  rw [← hj]
  constructor
  · intro M z
    rw [← pull_comp,← pull_comp,regular_cuts a M,pre_cuts j (M.pull a)]
    rfl
  intro z
  rw [← pull_comp,← pull_comp,regular_push right,pre_pull i,pre_pull j]
  exact Cycles.Change.cartesian left _

#print axioms pre_cuts
#print axioms regular_pre
end

local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := noeth Gr.scalar
local instance : AlgebraicGeometry.IsNoetherian Six.space.Y := source_noetherian _ Six.space
open H4.Stacks433.B.TwoGeneration (Q)

private theorem hyperplane_eq {u : Six.space.Y ⟶ plane.closure}
    (h : Cycles.Frames.FrameChange (O1.pull u) (Compactification.O1 (i:=0) firstStage)) :
    c₁ Six.space 0 Six.line = Work.T04.first (O1.pull u) 0 Six.space.qp := by
  rw [c₁,Six.line,Work.T04.first_asLine]
  apply ext_prime
  intro x
  rw [Work.T04.first_prime,Work.T04.first_prime]
  exact Cycles.Frames.firstPrime_invariant _ h 0 x

private theorem powers {u : Six.space.Y ⟶ plane.closure} [Flat u]
    (c : PreservesCut u) (n : ℕ) (z : Z plane.closure) :
    ∃ w : Z plane.closure,
      (Work.T04.first O1 0 qp ^ n) (cl 0 z) = cl 0 w ∧
      (Work.T04.first (O1.pull u) 0 Six.space.qp ^ n) (cl 0 (pullCycle u z)) =
        cl 0 (pullCycle u w) := by
  induction n with
  | zero => exact ⟨z,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨w,a,b⟩ := ih
    refine ⟨cutCycle O1 w,?_,?_⟩
    · rw [pow_succ']
      exact (congrArg (Work.T04.first O1 0 qp) a).trans (cut_cl _ _ _ _)
    rw [pow_succ',c]
    exact (congrArg (Work.T04.first (O1.pull u) 0 Six.space.qp) b).trans (cut_cl _ _ _ _)

/-- 整数係数で全次数の商束の作用を通常の Gr から制限する。 -/
theorem restrict (i : ℕ) (x : CH Gr.scheme 0) :
    Gr.restrictCH (U i x) = Q i (Gr.restrictCH x) := by
  obtain ⟨u,sq,⟨e⟩⟩ := fiber_square
  have := Gr.atlas.rank.integral
  have : Flat u := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨c,g⟩ := regular_pre (IAS.inclusion Gr.π) Gr.atlas.bundle sq
  obtain ⟨z,rfl⟩ := cl_surj 0 x
  have lift : pullB space 0 (cl 0 z) = cl 0 (pullCycle π z) := Fiber.flatPull_cl π 0 z
  have lift' : pullB Six.space 0 (Gr.restrictCH (cl 0 z)) =
      cl 0 (pullCycle u (pullCycle π z)) := by
    rw [forget_cl,pullB,Fiber.flatPull_cl,Work.T10.pull_square u π Six.space.f forget sq.w]
  obtain ⟨w,a,b⟩ := powers c (6+i) (pullCycle π z)
  rw [cut,Six.quotient_cut,hyperplane_eq e,lift,lift',a,b]
  change Gr.restrictCH (cl 0 (pushCycle π w)) = cl 0 (pushCycle Six.space.f (pullCycle u w))
  rw [forget_cl]
  exact congrArg (cl 0) (g w)

#print axioms restrict

end H4.Stacks433.Two.Universal
end
