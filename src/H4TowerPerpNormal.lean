import H4TowerPerpRays

/-! # 一次形式を十五座標から六座標に移す

座標変換は基底の任意の変換と可換。係数は基底の局所環で扱う。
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

theorem ray_pull (u : T ⟶ z.Y) [IsOpenImmersion u] (x : T ⟶ Gr.chart)
    (base : (u ≫ z.ground) = x ≫ Gr.ι e)
    {a : Y ⟶ z.atInfinity} {π : Y ⟶ X} {r : X ⟶ T}
    (sq : IsPullback a π z.rays (r ≫ u)) :
    let y := Homogeneous.read a (packet z)
    Spans (six e y) ∧ Homogeneous.Represents π (six e y) ∧
      Homogeneous.Same (Two.Six.Local.extend e (π ≫ r ≫ x) (pick e y)) y := by
  let b := pullback.snd z.rays u
  let t := pullback.fst z.rays u
  let h := IsPullback.of_hasPullback z.rays u
  obtain ⟨w,hw,hb⟩ : ∃ w, (w ≫ t) = a ∧ IsPullback w π b r :=
    ⟨_,h.lift_fst ..,sq.of_right' h⟩
  obtain ⟨gy,rep,recov⟩ := ray_coordinates z e u x base
  have map : Homogeneous.read w (six e (Homogeneous.read t (packet z))) =
      six e (Homogeneous.read a (packet z)) := by
    rw [← hw,Homogeneous.read_comp]
    rfl
  have eq := recov.base w
  rw [extend_read,pick_read,← Homogeneous.read_comp,hw,← Category.assoc,hb.w,Category.assoc] at eq
  refine ⟨?_,?_,eq⟩
  · rw [← map]
    exact gy.base w
  · rw [← map]
    exact base_coordinates hb rep

def normal (x : X ⟶ Gr.chart) (v : Family X 14) : Family X 5 :=
  fun j t => ∑ i : V, X.presheaf.germ ⊤ t trivial (Gr.frame e x i j) * v i t

theorem normal_regular (x : X ⟶ Gr.chart) {L : Line X} {v : Family X 14}
    (hv : ∀ i, L.IsSection (v i)) (j) : L.IsSection (normal e x v j) :=
  combination v hv (fun i => Gr.frame e x i j)

theorem normal_read (x : X ⟶ Gr.chart) (v : Family X 14) (f : T ⟶ X) :
    Homogeneous.read f (normal e x v) = normal e (f ≫ x) (Homogeneous.read f v) := by
  funext j t
  simp only [Homogeneous.read,normal,Gr.frame_comp,Matrix.map_apply,map_sum,map_mul]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· * _) (f.germ_stalkMap_apply ⊤ t trivial (Gr.frame e x i j))

theorem form_normal (x : X ⟶ Gr.chart) (v : Family X 14) (y : Family X 15) :
    Polar.form (normal e x v) (six e y) =
      Polar.form v (Head.rest (Two.Six.Local.extend e x (pick e y))) := by
  funext t
  simp only [Polar.form,normal,six,Head.rest,Two.Six.Local.extend,Fin.cons_succ,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

#print axioms ray_pull
#print axioms normal_read
#print axioms form_normal
end H4.Stacks433.Perp
end
