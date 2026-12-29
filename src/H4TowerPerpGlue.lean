import H4TowerPerpLocal

/-! # 基底の開被覆に沿って超平面の射影束を貼り合わせる
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.Work.T06
open H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Perp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open H4.Stacks433.Homogeneous H4.Stacks433.EulerGeometry.Polar H4.Stacks433
variable {X Y T D Z : Scheme.{0}} {n : ℕ}
variable {k : Type} [Field k]

theorem glue (p : X ⟶ Spec (.of k)) (π : Y ⟶ X) (l : Line Y) (𝒰 : X.OpenCover.{0})
    (h : ∀ i, Fiber.Charts (𝒰.f i ≫ p) (pullback.snd π (𝒰.f i))
      (frames (l.pull (pullback.fst π (𝒰.f i)))) n) :
    Fiber.Charts p π (frames l) n := by
  choose 𝒱 hv using h
  refine ⟨𝒰.bind 𝒱,?_⟩
  rintro ⟨i,t⟩
  let v := (𝒱 i).f t
  let u := 𝒰.f i
  let s := v ≫ u
  change let w := s ≫ p
         ∃ j, IsPullback j (pullback.snd (projectiveMap k n) w) π s ∧
           Nonempty (((frames l).pull j).FrameChange
             ((Work.T04.Hyperplane.bundle (𝟙 (projectiveSpace k n))).pull
               (pullback.fst (projectiveMap k n) w)))
  dsimp only [s]
  rw [Category.assoc]
  obtain ⟨j,sq,⟨z⟩⟩ := hv i t
  refine ⟨_,sq.paste_horiz (IsPullback.of_hasPullback π u),⟨⟨z.scale,?_⟩⟩⟩
  let W : Scheme.{0} := pullback π u
  let g : W ⟶ Y := pullback.fst π u
  have eq {x y : W} (h : x ⤳ y) :
      (frames (l.pull g)).ratioGerm h = ((frames l).pull g).ratioGerm h := by
    rw [Frames.pull_ratio,Work.T06.ratio,Work.T06.ratio]
    exact (congrArg Units.val (map_div (Units.map (g.stalkMap x).hom.toMonoidHom)
      (l.frame (g x) (g x)) (l.frame (g y) (g x)))).symm
  intro x y H
  have he := z.law H
  rw [Frames.pull_ratio,eq,← Frames.pull_ratio] at he
  exact he

theorem linear_chart {π : Y ⟶ X} {u : T ⟶ X} {j : D ⟶ Y} [Mono j]
    (p : X ⟶ Spec (.of k)) {L : Line T} (M : Line Y)
    {x : Family T (n+1)} {y : Family (pullback π u) (n+1)}
    (hx : ∀ i, L.IsSection (x i)) (gx : Spans x)
    (hy : ∀ i, (M.pull (pullback.fst π u)).IsSection (y i)) (gy : Spans y)
    (rep : Homogeneous.Represents (pullback.snd π u) y)
    (eq : ∀ {R : Scheme.{0}} (g : R ⟶ pullback π u),
      Polar.form (Homogeneous.read (g ≫ pullback.snd π u) x) (Homogeneous.read g y) = 0 ↔
        ∃ w : R ⟶ D, (w ≫ j) = g ≫ pullback.fst π u) :
    Fiber.Charts (u ≫ p) (pullback.snd (j ≫ π) u)
      (frames ((M.pull j).pull (pullback.fst (j ≫ π) u))) n := by
  let a := pullback.fst (j ≫ π) u
  let b := pullback.snd (j ≫ π) u
  let i := pullback.lift (a ≫ j) b (by rw [Category.assoc]; exact pullback.condition)
  have ia : (i ≫ pullback.fst π u) = a ≫ j := pullback.lift_fst ..
  have sec (r) : ((M.pull j).pull a).IsSection (Homogeneous.read i y r) := by
    rw [← Line.pull_comp,← ia,Line.pull_comp]
    exact section_read (hy r) i
  exact Polar.Incidence.charts (u ≫ p) (cut_chart rep eq) hx gx sec (gy.base i)

#print axioms glue
#print axioms linear_chart
end H4.Stacks433.Perp
end
