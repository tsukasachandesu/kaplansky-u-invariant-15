import H4A3Projective

/-! # 局所座標と超平面束を保ったまま射影束を基底変換する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line projectiveMap projectiveSpace)
open H4.Work.T06 (frames)

open H4.Work.T04.Hyperplane
namespace H4.Stacks433.Fiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {X Y V W : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {f : Y ⟶ X} {n : ℕ} {g : W ⟶ Y} {r : W ⟶ V} {b : V ⟶ X}

theorem Charts.pull_charts {L : Frames Y} (c : Charts p f L n)
    {q : V ⟶ Spec (.of k)} (sq : IsPullback g r f b) (e : (b ≫ₘ p) = q) :
    Charts q r (L.pull g) n := by
  obtain ⟨𝒰,h⟩ := c
  refine ⟨𝒰.pullback₁ b,?_⟩
  intro (i : 𝒰.I₀)
  let u := pullback.snd b (𝒰.f i)
  let j := pullback.fst b (𝒰.f i)
  have hu : (j ≫ₘ b) = u ≫ₘ 𝒰.f i := pullback.condition
  let t := 𝒰.f i ≫ₘ p
  let a := pullback.fst (projectiveMap k n) (j ≫ₘ q)
  let d := pullback.snd (projectiveMap k n) (j ≫ₘ q)
  have top : IsPullback a d (projectiveMap k n) (u ≫ₘ t) := by
    have eq : (u ≫ₘ t) = j ≫ₘ q := by
      unfold t
      rw [← Category.assoc,← hu,Category.assoc,e]
    rw [eq]
    exact .of_hasPullback _ _
  have small := IsPullback.of_hasPullback (projectiveMap k n) t
  obtain ⟨s,hs,sq'⟩ : ∃ s, (s ≫ₘ pullback.fst (projectiveMap k n) t) = a ∧
      IsPullback s d (pullback.snd (projectiveMap k n) t) u :=
    ⟨_,small.lift_fst _ _ _,top.of_right' small⟩
  obtain ⟨v,hv,⟨chg⟩⟩ := h i
  have big := sq'.paste_horiz hv
  rw [← hu] at big
  obtain ⟨w,hw,loc⟩ : ∃ w, (w ≫ₘ g) = s ≫ₘ v ∧ IsPullback w d r j :=
    ⟨_,sq.lift_fst _ _ _,big.of_right' sq⟩
  refine ⟨w,loc,?_⟩
  obtain ⟨z⟩ := Work.T09.Direct.pull_change s chg
  have ep : ((bundle (𝟙 (projectiveSpace k n))).pull (pullback.fst (projectiveMap k n) t)).pull s =
      (bundle (𝟙 (projectiveSpace k n))).pull a := by rw [← hs]; rfl
  have el : (L.pull v).pull s = (L.pull g).pull w := by
    change L.pull (s ≫ₘ v) = L.pull (w ≫ₘ g)
    rw [hw]
  rw [el,ep] at z
  exact ⟨z⟩

theorem Charts.pull_line {l : Line Y} (c : Charts p f (frames l) n)
    {q : V ⟶ Spec (.of k)} (sq : IsPullback g r f b) (e : (b ≫ₘ p) = q) :
    Charts q r (frames (l.pull g)) n := by
  obtain ⟨𝒰,h⟩ := c.pull_charts sq e
  refine ⟨𝒰,fun i => ?_⟩
  obtain ⟨v,hv,⟨z⟩⟩ := h i
  refine ⟨v,hv,⟨⟨z.scale,?_⟩⟩⟩
  have eq {x y : W} (t : x ⤳ y) :
      (frames (l.pull g)).ratioGerm t = ((frames l).pull g).ratioGerm t := by
    rw [Frames.pull_ratio,Work.T06.ratio,Work.T06.ratio]
    exact (congrArg Units.val (map_div (Units.map (g.stalkMap x).hom.toMonoidHom)
      (l.frame (g x) (g x)) (l.frame (g y) (g x)))).symm
  intro x y t
  rw [Frames.pull_ratio,eq,← Frames.pull_ratio]
  exact z.law t

#print axioms Charts.pull_line
end H4.Stacks433.Fiber
