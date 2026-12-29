import H4EulerDouble
import H4BGapProjective

/-!
# 二重の射影束から第一 Segre 作用の二乗を持ち上げる

相対次元 1 の射影束 Y → W に対し Y ×[W] Y の二つの超平面を
それぞれ二回作用させる。余分な一次項が二度現れるため、法 2 で消える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)
variable (W : Source p) (V : Source (W.f ≫ₘ p)) [Smooth V.f] [GeometricallyIntegral V.f]
    (l : Line V.Y)

omit [IsIntegral P] in
theorem twice_transfer [IsLocallyNoetherian W.Y] (z w : Carrier V.Y) (y : CH W.Y 8)
    (e : w.1 = fiberSeries W V l 1 1 z.1)
    (t : let b : AddMonoid.End (CH V.Y 8) := fiberSeries W V l 1 1
         w.2.1 = b z.2.1 + pullB V 8 y) :
    let a := baseSeries W V l 1 1
    (twice W V l w).1 = a (twice W V l z).1 ∧
    (twice W V l w).2.1 = a (twice W V l z).2.1 + a y := by
  let a := baseSeries W V l 1 1
  let b : AddMonoid.End (CH V.Y 8) := fiberSeries W V l 1 1
  let h := c₁ V 8 l
  have move (i : ℕ) (x : CH V.Y 8) : send V ((h^i) (b x)) = a (send V ((h^i) x)) := by
    have eq : (h^i) (b x) = b ((h^i) x) :=
      DFunLike.congr_fun ((fiber_line_commute W V l 1 1).pow_left i).eq x
    rw [eq]
    exact moved_push (W:=W) (Y:=composite W V) V.f rfl V projections l (1+1)
      (Work.T03.descend _ V) _
  constructor
  · change send V ((h^2) w.1) = a (send V ((h^2) z.1))
    rw [e]
    exact move 2 _
  have ht : w.2.1 = b z.2.1 + pullB V 8 y := t
  rw [twice_snd,twice_snd,e,ht]
  change send V ((h^2) (b z.2.1 + pullB V 8 y)) + 2 • send V ((h^5) (b z.1)) =
    a (send V ((h^2) z.2.1) + 2 • send V ((h^5) z.1)) + a y
  rw [map_add,map_add,move,move,map_add,map_nsmul,add_right_comm]
  rfl

def doublePoint : Carrier W.Y :=
  let Y := composite W V
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  let L := l.pull (pullback.snd V.f V.f)
  twice W V l (twice Y R L (fundamental (chernData M) (composite Y R)))

theorem double_point (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) 1) :
    let x := prime 8 (genericPoint W.Y)
    let a := baseSeries W V l 1
    let z := doublePoint M W V l
    z.1 = a 1 (a 1 x) ∧ z.2.1 = Todd.t (cap M projections W) (a 1 (a 1 x)) +
      2 • a 1 (extra a x) := by
  have := source_noetherian p W
  have := source_noetherian _ V
  let Y := composite W V
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  let v := pullback.snd V.f V.f
  let L := l.pull v
  let x := prime 8 (genericPoint W.Y)
  let a := baseSeries W V l 1
  let b : ℕ → AddMonoid.End (CH V.Y 8) := fiberSeries W V l 1
  let z := fundamental (chernData M) Y
  let w := twice Y R L (fundamental (chernData M) (composite Y R))
  have sq : IsPullback v R.f V.f V.f := (IsPullback.of_hasPullback V.f V.f).flip
  have eq : (V.f ≫ₘ W.f ≫ₘ p) = Y.f ≫ₘ p := (Category.assoc ..).symm
  have cR := c.pull_line sq eq
  have r := twice_fundamental M Y R L cR
  have hw : w.1 = b 1 z.1 := r.1
  have ht : w.2.1 = b 1 z.2.1 + pullB V 8 (extra a x) := by
    have move (i : ℕ) (y : CH W.Y 8) : pullB V 8 (a i y) = b i (pullB V 8 y) :=
      moved_pull (W:=W) (Y:=Y) V.f rfl V projections l (1+i) y
    rw [extra_natural (pullB V 8) a b move x]
    have e : pullB V 8 x = prime 8 (genericPoint V.Y) := flatPull_top V.f 8
    rw [e]
    exact r.2
  obtain ⟨h₁,h₂⟩ := twice_transfer W V l z w (extra a x) hw ht
  have h := twice_fundamental M W V l c
  have comm (y : CH W.Y 8) :
      a 1 (Todd.t (cap M projections W) y) = Todd.t (cap M projections W) (a 1 y) :=
    DFunLike.congr_fun (moment_t M W V l 1 1).eq y
  refine ⟨h₁.trans (congrArg (a 1) h.1), h₂.trans ?_⟩
  have et : (twice W V l z).2.1 = a 1 (Todd.t (cap M projections W) x) + extra a x := h.2
  change a 1 (twice W V l z).2.1 + a 1 (extra a x) = _
  rw [et,map_add,comm,comm,add_assoc,two_nsmul]

#print axioms double_point
end H4.Stacks433.EulerGeometry
