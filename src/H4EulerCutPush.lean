import H4EulerTotal
import H4EulerSecond
import H4EulerCompute

/-!
# 超平面で j 回切った射影束の Euler 式と順像

整数、任意の法、底が標的と一致する場合に同じ三次式を用いる。
二次係数はこの操作を二度適用した値と三乗の対の和から得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open Cotangent

/-- 超平面で切った後に残る相対二次項。 -/
def quadraticImage {R : Type} [Ring R] (r : ℕ) (a : ℕ → R) (j : ℕ) : R :=
  4 * cubicImage r a (cubicImage r a (powerImage r a)) j - 7 * pairAt r a j

theorem quadratic_zero {R : Type} [Ring R] (r : ℕ) (a : ℕ → R) :
    quadraticImage r a 0 = relativeImage r a := by
  simp only [quadraticImage,relativeImage,pairAt,pairSum,pow_zero,one_mul]

variable {k : Type} [Field k] [CharZero k] (m : ℤ)

/-- 二つの底の選び方に共通な、垂直方向の三つの順像。 -/
theorem vertical_actions {X : Scheme.{0}} {s : X ⟶ Spec (.of k)} [Smooth s]
    [AlgebraicGeometry.IsNoetherian X] (V : Source s) [Smooth V.f] [GeometricallyIntegral V.f]
    {t : V.Y ⟶ Spec (.of k)} [Smooth t] (eq : V.f ≫ₘ s = t)
    (R : Source t) [Smooth R.f] [GeometricallyIntegral R.f]
    {u : R.Y ⟶ V.Y} (sq : IsPullback u R.f V.f V.f) (l : Line V.Y) {r : ℕ}
    (chart : Fiber.Charts s V.f (frames l) r) (j : ℕ) (x : CH X m) :
    letI := source_noetherian s V
    let h := c₁ V m l
    let a := seriesAt m V l r
    let b := seriesAt m R (l.pull u) r
    let d := twisted r h b
    let f := properPush V.f (Work.T03.descend _ V) m
    let y := (h^j) (pullB V m x)
    f y = powerImage r a j x ∧
    f ((-Todd.t d) y) = cubicImage r a (powerImage r a) j x ∧
    f ((4 * Todd.t d ^ 2 - 7 * Todd.pairCubes d : AddMonoid.End (CH V.Y m)) y) =
      quadraticImage r a j x := by
  subst t
  have := source_noetherian s V
  let h := c₁ V m l
  let a := seriesAt m V l r
  let b := seriesAt m R (l.pull u) r
  let g := pullB V m
  let f := properPush V.f (Work.T03.descend _ V) m
  let v := powerImage r a
  let d := twisted r h b
  let t := -Todd.t d
  have move (i : ℕ) (y : CH X m) : g (a i y) = b i (g y) :=
    moment_pull_at m rfl V R l sq (r+i) y
  have z : b 0 = 1 := DFunLike.ext _ _
    (normalized_at m R _ (chart.base_change_line (V.f ≫ₘ s) sq)).2
  have comm (i : ℕ) : Commute h (b i) := moment_line_at m R _ V.qp l _
  have bb : ∀ i j, Commute (b i) (b j) := series_commute_at m R R _ _ _ _
  have push (n : ℕ) (y : CH X m) :
      f ((h^n) (g y)) = if r ≤ n then a (n-r) y else 0 := by
    split
    · rename_i ge
      have e : a (n-r) y = f ((h^(r+(n-r))) (g y)) := rfl
      rw [e,Nat.add_sub_of_le ge]
    · rename_i lt
      have lt' := Nat.lt_of_not_ge lt
      exact (chart.projection V.qp m n lt'.le y).trans (if_neg lt'.ne)
  have zero (n : ℕ) (y : CH X m) : f ((h^n) (g y)) = v n y := by
    rw [push]
    unfold v powerImage
    split <;> rfl
  have one : ∀ n y, (f.comp t) ((h^n) (g y)) = cubicImage r a v n y :=
    push_cubic r a b h g f move comm z bb v zero
  have two : f (t (t ((h^j) (g x)))) = cubicImage r a (cubicImage r a v) j x :=
    push_cubic r a b h g (f.comp t) move comm z bb _ one j x
  refine ⟨zero j x,one j x,?_⟩
  have sq' (a : AddMonoid.End (CH V.Y m)) : a^2 = (-a)^2 := by
    apply AddMonoidHom.ext
    intro y
    change a (a y) = -(a (-a y))
    rw [map_neg,neg_neg]
  rw [sq' (Todd.t d)]
  change f (4 • t (t ((h^j) (g x))) - 7 • Todd.pairCubes d ((h^j) (g x))) = _
  rw [map_sub,map_nsmul,map_nsmul,two,shifted_action r a b h g f move comm push]
  rfl

#print axioms vertical_actions

variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]

/-- 標的自身が底の場合、水平項はない。 -/
theorem source_push (V : Source p) (l : Line V.Y) {r : ℕ}
    (c : Fiber.Charts p V.f (frames l) r) (j : ℕ) (x : CH P m) :
    letI := c.smooth
    letI := c.integral
    letI := base_compact V
    letI := H4.Generic.Cycles.Diagonal.noeth p
    let a := A3.act p m (A4.segreSeries V l r)
    let d := tangentAt V m
    let y := (c₁ V m l^j) (pullB V m x)
    let f := properPush V.f (Work.T03.descend _ V) m
    f y = powerImage r a j x ∧
    f (Todd.t d y) = cubicImage r a (powerImage r a) j x ∧
    f (Todd.t2 d y) = quadraticImage r a j x := by
  have := c.smooth
  have := c.integral
  have := base_compact V
  have := H4.Generic.Cycles.Diagonal.noeth p
  have := source_noetherian p V
  have h := (along_terms m V V (𝟙 _) (Category.id_comp V.f) l c).2
  dsimp only [alongSeries] at h
  rw [along_identity,pull_identity] at h
  dsimp only
  rw [segre_action m V l c,h.1,h.2]
  exact vertical_actions m V rfl (secondCopy V) (across_square V V) l c j x

#check source_push
#print axioms source_push

variable (W : Source p) (V : Source (W.f ≫ₘ p)) (l : Line V.Y)
    {r : ℕ} (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)

include c in
/-- 中間の底 W がある場合の同じ三式。任意の底の類と超平面の冪に同時に使える。 -/
theorem total_push (j : ℕ) (x : CH W.Y m) :
    letI := source_noetherian p W
    letI := c.smooth
    letI := c.integral
    let a := A3.act (W.f ≫ₘ p) m (A4.segreSeries V l r)
    let d := tangentAt (composite W V) m
    let b := tangentAt W m
    let y := (c₁ V m l^j) (pullB V m x)
    let f := properPush V.f (Work.T03.descend _ V) m
    let z := powerImage r a j x
    let t := cubicImage r a (powerImage r a) j x
    f y = z ∧
    f (Todd.t d y) = Todd.t b z + t ∧
    f (Todd.t2 d y) = Todd.t2 b z + Todd.t b t + quadraticImage r a j x := by
  have := c.smooth
  have := c.integral
  have := source_noetherian p W
  have := source_noetherian _ V
  let Y := composite W V
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  let v : ℕ → AddMonoid.End (CH V.Y m) := baseAt m W V
  let a := seriesAt m V l r
  let s := verticalAt m W V l r
  let f := properPush V.f (Work.T03.descend _ V) m
  let y := (c₁ V m l^j) (pullB V m x)
  have eq : (V.f ≫ₘ W.f ≫ₘ p) = Y.f ≫ₘ p := (Category.assoc ..).symm
  have sq : IsPullback (pullback.snd V.f V.f) R.f V.f V.f := (IsPullback.of_hasPullback V.f V.f).flip
  obtain ⟨h₀,h₁,h₂⟩ := vertical_actions m V eq R sq l c j x
  have move (i : ℕ) (z : CH V.Y m) : f (v i z) = tangentAt W m i (f z) :=
    along_push m W Y V.f rfl (Work.T03.descend _ V) i z
  have e (z : CH V.Y m) := Todd.commute f v (tangentAt W m) move z
  obtain ⟨p₁,p₂⟩ := (total_terms m W V l c).2
  dsimp only
  rw [segre_action m V l c,p₁,p₂]
  refine ⟨h₀,?_,?_⟩
  · change f (Todd.t v y + (-Todd.t s) y) = _
    rw [map_add,(e y).1,h₀,h₁]
  change f (Todd.t2 v y + Todd.t v ((-Todd.t s) y) +
    (4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s : AddMonoid.End (CH V.Y m)) y) = _
  rw [map_add,map_add,(e y).2,(e _).1,h₀,h₁,h₂]

#check total_push
#print axioms total_push

end H4.Stacks433.EulerGeometry
end
