import H4EulerRelative
import H4EulerIntegration
import H4BGapProjective

/-!
# 射影束の二次補正の順像

相対項の順像は 4 の倍数になる。残るのは一次の順像に
底の一次補正を施した項だけである。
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

open B

section
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

private theorem push_pair (f : H →+ G) (d v s : ℕ → AddMonoid.End H)
    (a : ℕ → AddMonoid.End G) (x : H) (hx : f x = 0)
    (compat : ∀ i y, f (v i y) = a i (f y))
    (lin : Todd.t d = Todd.t v + -Todd.t s)
    (quad : Todd.t2 d = Todd.t2 v + Todd.t v * (-Todd.t s) +
      (4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s))
    (pair : ∃ z : G, f (Todd.pairCubes s x) = (4 : ℤ) • z) :
    ∃ z : G, f (Todd.t2 d x) = Todd.t a (f (Todd.t d x)) + (4 : ℤ) • z := by
  obtain ⟨z,hz⟩ := pair
  refine ⟨f ((Todd.t s ^ 2) x) - 7 • z,?_⟩
  have e (y : H) := Todd.commute f v a compat y
  rw [quad,lin]
  change f (Todd.t2 v x + Todd.t v (-Todd.t s x) +
    (4 • (Todd.t s ^ 2) x - 7 • Todd.pairCubes s x)) =
      Todd.t a (f (Todd.t v x + -Todd.t s x)) + _
  rw [map_add,map_add,map_sub,map_nsmul,map_nsmul,hz,(e x).2,(e _).1,map_add,(e x).1,hx,
    map_zero,map_zero,zero_add,zero_add,smul_sub,smul_comm (4 : ℤ) (7 : ℕ)]
  simp only [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, natCast_zsmul]

end

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)
variable (W : Source p) (V : Source (W.f ≫ₘ p)) [Smooth V.f] [GeometricallyIntegral V.f]
    (l : Line V.Y) (r : ℕ)

omit [IsIntegral P] in
theorem pair_four_push (hr : 0 < r) (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)
    (x : CH W.Y 8) :
    letI := source_noetherian p W
    ∃ z : CH W.Y 8, send V (Todd.pairCubes (relativeSeries W V l r) (pullB V 8 x)) =
      (4 : ℤ) • z := by
  have := source_noetherian p W
  have := source_noetherian _ V
  let a := baseSeries W V l r
  let b : ℕ → AddMonoid.End (CH V.Y 8) := fiberSeries W V l r
  let h := c₁ V 8 l
  let u := pullB V 8
  have move (i : ℕ) (y : CH W.Y 8) : u (a i y) = b i (u y) :=
    moved_pull (W:=W) (Y:=composite W V) V.f rfl V projections l (r+i) y
  have push (j : ℕ) (y : CH W.Y 8) :
      send V ((h^j) (u y)) = if r ≤ j then a (j-r) y else 0 := by
    split
    · rename_i ge
      have e : a (j-r) y = send V ((h^(r+(j-r))) (u y)) := rfl
      rw [e,Nat.add_sub_of_le ge]
    · rename_i lt
      have lt' := Nat.lt_of_not_ge lt
      exact (c.projection V.qp 8 j lt'.le y).trans (if_neg lt'.ne)
  have ha : a 0 = 1 := DFunLike.ext _ _ (normalized V l c.fibers).2
  have aa : ∀ i j, Commute (a i) (a j) := series_commute V V l l r r
  exact four_action r a b h u (send V) move (fiber_line_commute W V l r) push ha aa hr x

theorem second_push (hr : 0 < r) (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)
    (x : CH W.Y 8) :
    letI := source_noetherian p W
    let d := cap M projections (composite W V)
    let a := cap M projections W
    let y := pullB V 8 x
    ∃ z : CH W.Y 8, send V (Todd.t2 d y) =
      Todd.t a (send V (Todd.t d y)) + (4 : ℤ) • z := by
  have := source_noetherian p W
  have := source_noetherian _ V
  let v : ℕ → AddMonoid.End (CH V.Y 8) := fromBase M W V
  have low : send V (pullB V 8 x) = 0 :=
    (c.projection V.qp 8 0 hr.le x).trans (if_neg hr.ne)
  have compat (i : ℕ) (y : CH V.Y 8) :
      send V (v i y) = cap M projections W i (send V y) :=
    cap_push (W:=W) (Y:=composite W V) V.f rfl projections M (Work.T03.descend _ V) i y
  exact push_pair (send V) _ v (relativeSeries W V l r) _ _ low compat
    (cap_twist M W V l r c) (cap_pair M W V l r c) (pair_four_push W V l r hr c x)

#print axioms second_push
end H4.Stacks433.EulerGeometry
