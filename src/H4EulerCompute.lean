import H4EulerRemainder
import H4EulerPush

/-! # 射影束の相対補正を任意の次数で積分する

超平面の冪に対する順像の列を更新する操作を二度用いると
一次式の平方の順像が得られる。底に戻った作用素だけで記述する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section

variable {G K : Type} [AddCommGroup G] [AddCommGroup K] (r : ℕ)
    (a : ℕ → AddMonoid.End G) (b : ℕ → AddMonoid.End K)
    (h : AddMonoid.End K) (u : G →+ K) (f : K →+ G)
    (move : ∀ i y, u (a i y) = b i (u y))
    (hc : ∀ i, Commute h (b i)) (hb : b 0 = 1) (bb : ∀ i j, Commute (b i) (b j))

include move hc hb bb in
theorem push_cubic (v : ℕ → AddMonoid.End G)
    (push : ∀ j y, f ((h^j) (u y)) = v j y) (j : ℕ) (y : G) :
    f ((-Todd.t (twisted r h b)) ((h^j) (u y))) = cubicImage r a v j y := by
  have step (i : ℕ) (z : G) : (h^j) (u (a i z)) = b i ((h^j) (u z)) := by
    rw [move]
    exact DFunLike.congr_fun ((hc i).pow_left j).eq _
  have t := (Todd.commute ((h^j).comp u) a b step y).1
  change (h^j) (u (Todd.t a y)) = Todd.t b ((h^j) (u y)) at t
  have g (n : ℕ) (x : G) : f ((h^n) ((h^j) (u x))) = v (j+n) x := by
    change f (((h^n)*(h^j)) (u x)) = _
    rw [← pow_add,Nat.add_comm,push]
  have g₁ (x : G) : f (h ((h^j) (u x))) = v (j+1) x := g 1 x
  rw [cubic_apply r h b hb hc bb,← t,← step,← step,← step]
  rw [map_sub,map_add,map_add,map_sub,map_neg,push,map_nsmul,map_nsmul,map_nsmul,map_nsmul,
    g,g,g₁,g₁]
  rfl

variable (push : ∀ j y, f ((h^j) (u y)) = if r ≤ j then a (j-r) y else 0)

include move hc hb bb push in
theorem push_relative (y : G) :
    let s := twisted r h b
    f ((4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s : AddMonoid.End K) (u y)) = relativeImage r a y := by
  let t := -Todd.t (twisted r h b)
  let v := powerImage r a
  have start (j : ℕ) (x : G) : f ((h^j) (u x)) = v j x := by
    rw [push]
    unfold v powerImage
    split <;> rfl
  have one : ∀ j x, (f.comp t) ((h^j) (u x)) = cubicImage r a v j x :=
    push_cubic r a b h u f move hc hb bb v start
  have two : f (t (t (u y))) = cubicImage r a (cubicImage r a v) 0 y :=
    push_cubic r a b h u (f.comp t) move hc hb bb _ one 0 y
  dsimp only
  rw [← neg_sq (Todd.t (twisted r h b))]
  change f (4 • t (t (u y)) - 7 • Todd.pairCubes (twisted r h b) (u y)) = _
  rw [map_sub,map_nsmul,map_nsmul,two,sum_action r a b h u f move hc push]
  rfl

end

theorem eight_end (X : Scheme.{0}) : (8 : AddMonoid.End (CH X 8)) = 0 := by
  apply AddMonoidHom.ext
  intro x
  change (8 : ℕ) • x = 0
  rw [← natCast_zsmul]
  exact multiple_zero 8 x

open B Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)
    (W : Source p) (V : Source (W.f ≫ₘ p)) [Smooth V.f] [GeometricallyIntegral V.f]
    (l : Line V.Y) {r : ℕ} (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)

include c in
omit [IsIntegral P] in
theorem relative_push (hr : 0 < r) (x : CH W.Y 8) :
    letI := source_noetherian p W
    let s := relativeSeries W V l r
    send V ((4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s : AddMonoid.End (CH V.Y 8)) (pullB V 8 x)) =
      remainder r (baseSeries W V l r) x := by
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
  have e := push_relative r a b h u (send V) move (fiber_line_commute W V l r)
    (fiber_series_zero W V l r c) (fiber_series_commute W V l r) push x
  rw [relative_image r a ha aa (eight_end _) hr] at e
  exact e

#print axioms push_cubic
#print axioms push_relative
#print axioms relative_push


include c in
/-- 正の相対次元での二次補正の順像。法 8 の剰余項まで求める。 -/
theorem second_exact (hr : 0 < r) (x : CH W.Y 8) :
    letI := source_noetherian p W
    let d := cap M projections (composite W V)
    let a := cap M projections W
    let y := pullB V 8 x
    send V (Todd.t2 d y) = Todd.t a (send V (Todd.t d y)) + remainder r (baseSeries W V l r) x := by
  have := source_noetherian p W
  have := source_noetherian _ V
  let v : ℕ → AddMonoid.End (CH V.Y 8) := fromBase M W V
  let a := cap M projections W
  let s := relativeSeries W V l r
  let y := pullB V 8 x
  have low : send V y = 0 := (c.projection V.qp 8 0 hr.le x).trans (if_neg hr.ne)
  have compat (i : ℕ) (z : CH V.Y 8) : send V (v i z) = a i (send V z) :=
    cap_push (W:=W) (Y:=composite W V) V.f rfl projections M (Work.T03.descend _ V) i z
  have e (z : CH V.Y 8) := Todd.commute (send V) v a compat z
  have rel := relative_push W V l c hr x
  dsimp only
  rw [cap_pair M W V l r c,cap_twist M W V l r c]
  change send V (Todd.t2 v y + Todd.t v (-Todd.t s y) +
    (4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s : AddMonoid.End (CH V.Y 8)) y) =
      Todd.t a (send V (Todd.t v y + -Todd.t s y)) + _
  rw [map_add,map_add,(e y).2,(e _).1,map_add,(e y).1,low,map_zero,map_zero,zero_add,zero_add]
  exact congrArg (_ + ·) rel

#print axioms second_exact

end H4.Stacks433.EulerGeometry

namespace H4.Stacks433.B
open EulerGeometry

local infixr:80 " ≫ₚ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (W : Source p)
    (V : Source (W.f ≫ₚ p)) (l : Line V.Y)
    {r : ℕ} (c : Fiber.Charts (W.f ≫ₚ p) V.f (frames l) r)

include c

/-- 任意の底の類を引き戻してから二つの補正項を順像で戻す。 -/
theorem projective_push_exact (M : Models p) (hr : 0 < r) (x : CH W.Y 8) :
    letI := source_noetherian p W
    letI := c.smooth
    letI := c.integral
    let d := cap M projections (composite W V)
    let y := pullB V 8 x
    let a := baseSeries W V l r
    let z := if r = 1 then (-2 : ℤ) • a 1 (a 1 x) else if r = 3 then (-4 : ℤ) • x else 0
    (EulerGeometry.send V (Todd.t d y),EulerGeometry.send V (Todd.t2 d y)) =
      (z,Todd.t (cap M projections W) z + EulerGeometry.remainder r a x) := by
  have := source_noetherian p W
  have := c.smooth
  have := c.integral
  have e := projective_first_exact W V l c M hr x
  dsimp only
  rw [second_exact M W V l c hr]
  exact congrArg (fun y => (y,Todd.t (cap M projections W) y +
    EulerGeometry.remainder r (baseSeries W V l r) x)) e

theorem projective_zero (M : Models p) (hr : 4 ≤ r) :
    Work.T06.lift (EulerGeometry.send V) (fundamental (chernData M) (composite W V)) = 0 := by
  have := source_noetherian p W
  have := source_noetherian _ V
  have := c.smooth
  have := c.integral
  let x := prime 8 (genericPoint W.Y)
  let y := prime 8 (genericPoint V.Y)
  have eq : pullB V 8 x = y := flatPull_top V.f 8
  have hz : EulerGeometry.send V y = 0 := by
    rw [← eq]
    exact (c.projection V.qp 8 0 (by omega) x).trans (if_neg (by omega))
  have h := projective_push_exact W V l c M (by omega) x
  dsimp only at h
  rw [eq,if_neg (show r ≠ 1 by omega),if_neg (show r ≠ 3 by omega),map_zero,
    EulerGeometry.remainder,if_neg (show r ≠ 1 by omega),if_neg (show r ≠ 2 by omega),
    AddMonoidHom.zero_apply,zero_add] at h
  exact Prod.ext hz h

/-- 相対次元 4 以上なら、任意本数の挿入後も三成分すべてが法 8 で消える。 -/
theorem projective_raw_zero (M : Models p) (hr : 4 ≤ r) (ls : List (Line W.Y)) (d : ℤ) :
    (raw (chernData M) (composite W V)).act d (ls.map (Line.pull V.f)) = 0 := by
  rw [act_eq]
  split
  · rw [send_pulled_lines (W:=W) (Y:=composite W V) V.f rfl (chernData M) (Work.T03.descend _ V)]
    change Work.T06.send (chernData M) W (Work.T06.act W ls
      (Work.T06.lift (EulerGeometry.send V) (fundamental (chernData M) (composite W V)))) = 0
    rw [projective_zero W V l c M hr,map_zero,map_zero]
  · rfl

#check projective_push_exact
#print axioms projective_push_exact
#print axioms projective_zero
#check projective_raw_zero
#print axioms projective_raw_zero

end H4.Stacks433.B
end
