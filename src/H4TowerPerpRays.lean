import H4TowerPerpPivots

/-! # 六平面を張る局所枠から射影束の座標を取り出す

六つの基準座標と、十五個の全座標への復元を同時に残す。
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

def packet : Family z.atInfinity 15 := Homogeneous.read z.edge (std z.homogeneous)

theorem packet_zero : packet z 0 = 0 := by
  rw [packet,std_read]
  exact (z.at_infinity z.edge).mpr ⟨𝟙 _,Category.id_comp _⟩

def six (y : Family Y 15) := Head.rest (pick e y)

theorem ray_coordinates (u : T ⟶ z.Y) [IsOpenImmersion u]
    (x : T ⟶ Gr.chart) (base : (u ≫ z.ground) = x ≫ Gr.ι e) :
    let a := pullback.fst z.rays u
    let b := pullback.snd z.rays u
    let y := Homogeneous.read a (packet z)
    Spans (six e y) ∧ Homogeneous.Represents b (six e y) ∧
      Homogeneous.Same (Two.Six.Local.extend e (b ≫ x) (pick e y)) y := by
  let a := pullback.fst z.rays u
  let b := pullback.snd z.rays u
  let p := pullback.fst z.projective u
  let q := pullback.snd z.projective u
  let i := pullback.lift (a ≫ z.edge) b (by
    rw [Category.assoc]; exact pullback.condition (f := z.rays) (g := u))
  have ip : (i ≫ p) = a ≫ z.edge := pullback.lift_fst ..
  have iq : (i ≫ q) = b := pullback.lift_snd ..
  have py : Homogeneous.read i (std (p ≫ z.homogeneous)) =
      Homogeneous.read a (packet z) := by
    rw [← std_read,← Homogeneous.read_comp,ip,Homogeneous.read_comp]
    rfl
  obtain ⟨_,gy,rep⟩ := z.frame_coordinates e u x base
  have bp : (p ≫ z.projective ≫ z.ground) = (q ≫ x) ≫ Gr.ι e := by
    rw [← Category.assoc,pullback.condition,Category.assoc,base,Category.assoc]
  have recov := (z.recover e p (q ≫ x) bp).base i
  rw [extend_read,pick_read,py,← Category.assoc,iq] at recov
  refine ⟨?_,?_,recov⟩
  · have sp := gy.base i
    rw [pick_read,py] at sp
    apply Head.rest_spans sp
    change Homogeneous.read a (packet z) 0 = 0
    funext t
    rw [Homogeneous.read,packet_zero,Pi.zero_apply,map_zero,Pi.zero_apply]
  · have h := cut_coordinates z.edge z.projective u rep (by
      intro R t
      rw [pick_read,std_read,← Category.assoc]
      exact z.at_infinity _)
    change Homogeneous.Represents b (Head.rest (Homogeneous.read i
      (pick e (std (p ≫ z.homogeneous))))) at h
    rw [pick_read,py] at h
    exact h

#print axioms packet_zero
#print axioms ray_coordinates
end H4.Stacks433.Perp
end
