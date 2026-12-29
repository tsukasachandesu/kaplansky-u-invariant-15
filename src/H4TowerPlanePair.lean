import H4TowerPlaneActual
import H4EulerIntegralCuts
import H4A5Whitney

/-! # 基本類と一次補正を同じ源の和で実現する
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Bertini H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3 H4.Stacks433.Cotangent
variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]

def baseClass (W : Source p) : CH P 0 :=
  sendAt 0 W (prime 0 (genericPoint W.Y))

def correction (W : Source p) : CH P 0 :=
  sendAt 0 W (Todd.t (tangentAt W 0) (prime 0 (genericPoint W.Y)))

/-- The first coordinate is integral. The second uses the same sources
and may absorb an even integral class. -/
inductive Realized (p : P ⟶ Spec (.of k)) [Smooth p] (d : ℤ) :
    CH P 0 → CH P 0 → Prop where
  | src (W : Source p) (hd : Corrected.codim W = d) :
      Realized p d (baseClass W) (correction W)
  | even (u : CH P 0) : Realized p d 0 ((2 : ℤ) • u)
  | add {x y z t} : Realized p d x y → Realized p d z t → Realized p d (x+z) (y+t)

namespace Realized
variable {d : ℤ} {x y z : CH P 0}
theorem zero : Realized p d 0 0 := by
  simpa only [smul_zero] using (even (p:=p) (d:=d) 0)

theorem adjust (h : Realized p d x y) (e : reduce 8 y = reduce 8 z) :
    Realized p d x z := by
  obtain ⟨u,hu⟩ := (reduce_exact 8 (z-y)).mp (by rw [map_sub,e,sub_self])
  have a := h.add (.even ((4 : ℤ) • u))
  rw [add_zero,← mul_smul,show (2:ℤ)*4 = 8 by decide,← hu,add_sub_cancel] at a
  exact a
end Realized

def powerTop (W : Source p) (L : Line W.Y) (n : ℕ) : CH P 0 :=
  sendAt 0 W ((c₁ W 0 L ^ n) (prime 0 (genericPoint W.Y)))

def powerFirst (W : Source p) (L : Line W.Y) (n : ℕ) : CH P 0 :=
  let z := prime 0 (genericPoint W.Y)
  let h := c₁ W 0 L
  sendAt 0 W ((h ^ n) (Todd.t (tangentAt W 0) z) + n • (h ^ (n+3)) z)

theorem generated_pull {L : Line X} (h : Bertini.Generated L) (f : Y ⟶ X) :
    Bertini.Generated (L.pull f) := by
  obtain ⟨ι,hι,s,hs,gen⟩ := h
  refine ⟨ι,hι,fun i => EulerGeometry.read f (s i),fun i => section_read (hs i) f,?_⟩
  intro y
  obtain ⟨j,hj⟩ := gen (f y)
  exact ⟨j,hj.map (f.stalkMap y).hom⟩

theorem power_reduce_at (W : Source p) (L : Line W.Y) (n : ℕ) (x : CH W.Y 0) :
    reduce 8 ((c₁ W 0 L ^ n) x) = (c₁ W 8 L ^ n) (reduce 8 x) := by
  have := source_noetherian p W
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (Work.T04.first_reduce W.qp (frames L) 8 _).trans (congrArg (c₁ W 8 L) ih)

#print axioms Realized.adjust
#print axioms generated_pull
#print axioms power_reduce_at
end H4.Stacks433.Plane
end
