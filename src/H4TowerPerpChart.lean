import H4TowerPerpTest

/-! # 十五座標の直交条件で切った族は相対次元四の射影束になる

基底は任意の体上のスキームでよい。各点で一つの非零値があれば足りる。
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
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Stacks433.Two.Six.Local
variable {K : Type} [Field K] (z : Plane K) (e : Gr.Index)

theorem packet_regular (i) : z.rayLine.IsSection (packet z i) :=
  section_read (std_regular z.homogeneous i) z.edge

theorem packet_spans : Spans (Head.rest (packet z)) :=
  Head.rest_spans ((std_spans z.homogeneous).base z.edge) (packet_zero z)

theorem eval_base (π : Y ⟶ X) (a : Y ⟶ z.atInfinity) (v : Family X 14) (u : T ⟶ X) :
    EulerGeometry.read (pullback.fst π u) (evalLine z π a v) =
    evalLine z (pullback.snd π u) (pullback.fst π u ≫ a) (Homogeneous.read u v) := by
  rw [evalLine,form_base,← Homogeneous.read_comp,pullback.condition,Homogeneous.read_comp,
    evalLine,Homogeneous.read_comp]
  rfl

variable {k : Type} [Field k] (p : X ⟶ Spec (.of k))
  {π : Y ⟶ X} {a : Y ⟶ z.atInfinity} {g : X ⟶ z.Y} (sq : IsPullback a π z.rays g)
  {L : Line X} {v : Family X 14} (hv : ∀ i, L.IsSection (v i)) (act : Active π (evalLine z π a v))
  (j : D ⟶ Y) [Mono j] (spec : ∀ (S : Scheme.{0}) (f : S ⟶ Y),
    EulerGeometry.read f (evalLine z π a v) = 0 ↔ ∃ h : S ⟶ D, (h ≫ j) = f)

include sq hv act spec in
theorem local_charts (b : T ⟶ z.Y) [IsOpenImmersion b]
    (x : T ⟶ Gr.chart) (base : (b ≫ z.ground) = x ≫ Gr.ι e)
    (u : Z ⟶ X) (r : Z ⟶ T) (hr : (u ≫ g) = r ≫ b) :
    Fiber.Charts (u ≫ p) (pullback.snd (j ≫ π) u)
      (frames (((z.rayLine.pull a).pull j).pull (pullback.fst (j ≫ π) u))) 4 := by
  let s := pullback.fst π u
  let t := pullback.snd π u
  have pb : IsPullback (s ≫ a) t z.rays (r ≫ b) :=
    hr ▸ (IsPullback.of_hasPullback π u).paste_horiz sq
  obtain ⟨gy,rep,recov⟩ := ray_pull z e b x base pb
  have ae := active_pull act u
  rw [eval_base] at ae
  obtain ⟨gs,ht⟩ := normal_test z e (r ≫ x) (Homogeneous.read u v) recov
  have se (i) : ((z.rayLine.pull a).pull s).IsSection
      (six e (Homogeneous.read (s ≫ a) (packet z)) i) := by
    rw [← Line.pull_comp]
    exact section_read (packet_regular z (Two.Six.Local.index e i.succ)) (s ≫ a)
  refine linear_chart p (z.rayLine.pull a)
    (normal_regular e (r ≫ x) (fun i => section_read (hv i) u)) (gs ae) se gy rep ?_
  intro R w
  refine (ht w).trans ?_
  rw [← eval_base,← show EulerGeometry.read (w ≫ s) (evalLine z π a v) =
    EulerGeometry.read w (EulerGeometry.read s (evalLine z π a v)) from
      funext (EulerGeometry.read_comp _ _ _),spec]

include sq hv act spec in
theorem charts :
    Fiber.Charts p (j ≫ π) (frames ((z.rayLine.pull a).pull j)) 4 := by
  let 𝒰 := Gr.cover.pullback₁ z.ground
  apply glue _ _ _ (𝒰.pullback₁ g)
  intro (i : Gr.cover.I₀)
  let w := pullback.snd z.ground (Gr.cover.f i)
  let b := pullback.fst z.ground (Gr.cover.f i)
  exact local_charts z (Gr.perm i) p sq hv act j spec b (w ≫ Gr.part i)
    (by rw [Category.assoc];exact pullback.condition) _ _ pullback.condition

#print axioms eval_base
#print axioms local_charts
#print axioms charts
end H4.Stacks433.Perp
end
