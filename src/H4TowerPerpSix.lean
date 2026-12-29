import H4TowerPerpChart
import H4TowerPerpEuler
import H4EulerGround

/-! # 六平面上の一次形式の消滅集合と最高 Chern 作用

直交条件が各ファイバーで真の超平面を与えるとき、任意の係数の Chow 群上で
六次の関係が成立する。表現性・切断スキーム・射影束の仮定はここで消える。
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

section
variable {k : Type} [Field k] {π : Y ⟶ X} {a : Y ⟶ z.atInfinity}
  {g : X ⟶ z.Y} (sq : IsPullback a π z.rays g) {L : Line X} {v : Family X 14}
  (hv : ∀ i, L.IsSection (v i)) (act : Active π (evalLine z π a v))

include sq hv act in
theorem cut (p : X ⟶ Spec (.of k)) :
    ∃ (W : Scheme.{0}) (j : W ⟶ Y), IsClosedImmersion j ∧
      Fiber.Charts p (j ≫ π) (frames ((z.rayLine.pull a).pull j)) 4 ∧
      ∀ y : Y, ¬ IsUnit (evalLine z π a v y) → y ∈ Set.range j := by
  let x := Homogeneous.read π v
  let y := Head.rest (Homogeneous.read a (packet z))
  have hx (i) : (L.pull π).IsSection (x i) := section_read (hv i) π
  have hy (i) : (z.rayLine.pull a).IsSection (y i) := section_read (packet_regular z i.succ) a
  have gx : Spans x := (spans_of_active (x:=v) (y:=y) act).base π
  have gy : Spans y := (packet_spans z).base a
  let r : Fin (15*15) ≃ Fin 15 × Fin 15 := finProdFinEquiv.symm
  let w : Family Y 224 := fun i => y (r i).1 * x (r i).2
  have hw (i) : ((z.rayLine.pull a).tensor (L.pull π)).IsSection (w i) :=
    Polar.product (hy _) (hx _)
  have gw : Spans w := by
    intro t
    obtain ⟨i,hi⟩ := gy t
    obtain ⟨j,hj⟩ := gx t
    obtain ⟨u,hu⟩ := r.surjective (i,j)
    refine ⟨u,?_⟩
    dsimp only [w]
    rw [hu]
    exact hi.mul hj
  obtain ⟨W,j,hj,spec,zero⟩ := Polar.locus (π ≫ p) (Polar.regular hx hy) hw gw
  exact ⟨W,j,hj,charts z p sq hv act j spec,zero⟩

end

section
open H4.Stacks433.Two.Ground
variable {k : Type} [Field k] [CharZero k]
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    (q : QuasiProjective p) (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]
    {g : X ⟶ Gr.ground} {a : B.Y ⟶ space.Y}
    (sq : IsPullback a B.f space.f g) (c : Fiber.Charts p B.f (frames (line.pull a)) 5)
    {L : Line X} {v : Family X 14}
    (hv : ∀ i, L.IsSection (v i))
    (act : Active B.f (evalLine plane B.f a v)) (m : ℤ)
include sq c hv act in
theorem vanishing :
    ∑ i ∈ Finset.range 7,
      coeffs B (line.pull a) m 5 i * (-first L q m)^(6-i) = 0 := by
  obtain ⟨W,j,hj,d,zero⟩ := cut plane sq hv act p
  let D := Polar.inside B j (line.pull a) d
  have hs : ((line.pull a).tensor (L.pull B.f)).IsSection (evalLine plane B.f a v) :=
    Polar.regular (fun i => section_read (hv i) B.f)
      (fun i => section_read (packet_regular plane i.succ) a)
  exact hyperplane q B D j rfl (line.pull a) c d L _ hs zero m
end

#print axioms cut
#print axioms vanishing
end H4.Stacks433.Perp
end
