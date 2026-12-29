import H4EulerHyperplane
import H4EulerSixAtlas

/-!
# 射影閉包の無限遠と普遍部分束の射影化

任意の基底変換で、無限遠の超平面を先頭座標で切り出す。
七つの座標から残る六つは商直線を表すのでファイバーは射影 5 空間になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped Matrix
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.LM H4.LM.Bertini H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Homogeneous
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.Two.Six.Local
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

attribute [local instance] MvPolynomial.gradedAlgebra
section
variable {T X Y Z : Scheme.{0}} {n : ℕ}
    (j : Y ⟶ Z) [Mono j] (p : Z ⟶ X) (u : T ⟶ X)

private theorem restrict_frame {L : Line Z} {s : Family (pullback p u) (n+1)}
    (sec : ∀ i, (L.pull (pullback.fst p u)).IsSection (s i)) (gen : Spans s)
    (rep : Represents (pullback.snd p u) s)
    (coord : ∀ {R : Scheme.{0}} (b : R ⟶ pullback p u), Homogeneous.read b s 0 = 0 ↔
      ∃ a : R ⟶ Y, (a ≫ₘ j) = b ≫ₘ pullback.fst p u) :
    InFrame (pullback.snd (j ≫ₘ p) u) ((L.pull j).pull (pullback.fst (j ≫ₘ p) u)) n := by
  let A := pullback.fst (j ≫ₘ p) u
  let B := pullback.snd (j ≫ₘ p) u
  let a := pullback.fst p u
  let b := pullback.snd p u
  have eq : (A ≫ₘ j) ≫ₘ p = B ≫ₘ u := by rw [Category.assoc]; exact pullback.condition
  let i := pullback.lift (A ≫ₘ j) B eq
  have ia : i ≫ₘ a = A ≫ₘ j := pullback.lift_fst ..
  have ib : i ≫ₘ b = B := pullback.lift_snd ..
  have : Mono i := by
    constructor
    intro R f g e
    apply pullback.hom_ext
    · apply (cancel_mono j).mp
      change (f ≫ₘ A) ≫ₘ j = (g ≫ₘ A) ≫ₘ j
      rw [Category.assoc,Category.assoc,← ia,← Category.assoc,e,Category.assoc]
    · change f ≫ₘ B = g ≫ₘ B
      rw [← ib,← Category.assoc,e,Category.assoc]
  have zero : Homogeneous.read i s 0 = 0 := (coord i).mpr ⟨A,ia.symm⟩
  have lift {R : Scheme.{0}} (f : R ⟶ pullback p u) (h : Homogeneous.read f s 0 = 0) :
      ∃ g, g ≫ₘ i = f := by
    obtain ⟨w,hw⟩ := (coord f).mp h
    have l : w ≫ₘ j ≫ₘ p = (f ≫ₘ b) ≫ₘ u := by
      rw [← Category.assoc,hw,Category.assoc,pullback.condition,Category.assoc]
    let g := pullback.lift w (f ≫ₘ b) l
    have ga : g ≫ₘ A = w := pullback.lift_fst ..
    have gb : g ≫ₘ B = f ≫ₘ b := pullback.lift_snd ..
    refine ⟨g,pullback.hom_ext ?_ ?_⟩
    · change (g ≫ₘ i) ≫ₘ a = _
      rw [Category.assoc,ia,← Category.assoc,ga,hw]
    change (g ≫ₘ i) ≫ₘ b = _
    rw [Category.assoc,ib,gb]
  have w := Head.in_frame sec gen rep i zero lift
  rw [← Line.pull_comp,ia,Line.pull_comp,ib] at w
  exact w
end

namespace Plane
variable {K : Type} [Field K] (z : Plane K) {T : Scheme.{0}}

/-- 無限遠の射影空間と交わらせる。 -/
abbrev atInfinity := pullback z.homogeneous (Head.embed K 14)
abbrev edge : z.atInfinity ⟶ z.closure := pullback.fst z.homogeneous (Head.embed K 14)
abbrev direction := pullback.snd z.homogeneous (Head.embed K 14)
abbrev rays := z.edge ≫ₘ z.projective
abbrev rayLine := (Work.T04.asLine z.O1).pull z.edge

theorem at_infinity (u : T ⟶ z.closure) :
    std (u ≫ₘ z.homogeneous) 0 = 0 ↔ ∃ w : T ⟶ z.atInfinity, (w ≫ₘ z.edge) = u := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := Head.factor K 14 h
    exact ⟨_,pullback.lift_fst u b hb.symm⟩
  rintro ⟨w,rfl⟩
  rw [Category.assoc,edge,pullback.condition,← Category.assoc]
  exact Head.first_zero _ _ _

theorem rays_chart (e : Gr.Index) (u : T ⟶ z.Y) [IsOpenImmersion u]
    (x : T ⟶ Gr.chart) (base : u ≫ₘ z.ground = x ≫ₘ Gr.ι e) :
    InFrame (pullback.snd z.rays u) (z.rayLine.pull (pullback.fst z.rays u)) 5 := by
  have a := z.frame_coordinates e u x base
  refine restrict_frame z.edge z.projective u a.1 a.2.1 a.2.2 ?_
  intro R b
  rw [pick_read,std_read,← Category.assoc]
  exact z.at_infinity _

theorem ray_charts : Fiber.Charts z.field z.rays (Work.T06.frames z.rayLine) 5 := by
  apply Homogeneous.charts _ _ _ (Gr.cover.pullback₁ z.ground)
  intro (j : Gr.cover.I₀)
  let b := pullback.snd z.ground (Gr.cover.f j)
  let a := pullback.fst z.ground (Gr.cover.f j)
  apply z.rays_chart (Gr.perm j) a (b ≫ₘ Gr.part j)
  rw [Category.assoc]
  exact pullback.condition

#print axioms at_infinity
#print axioms ray_charts
end Plane

end H4.Stacks433.Two.Six.Local
end
