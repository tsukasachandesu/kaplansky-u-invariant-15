import H4EulerShift
import H4EulerSecond
import H4EulerDecorated

/-! # 相対次元 4 以上の射影束の補正順像は零

底の準射影表示を使わずに、任意の三成分に対して
超平面を切っても残る相対次元が 4 以上なら補正作用が消えることを示す。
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

open Cotangent

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (B : Source p) (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

theorem source_images (M : Models p) (hr : 0 < r) (x : CH P 8) :
    letI := c.smooth
    letI := c.integral
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    let a := series B l r
    let d := cap M projections B
    let y := pullB B 8 x
    send B (Todd.t d y) = cubicImage r a (powerImage r a) 0 x ∧
      send B (Todd.t2 d y) = remainder r a x := by
  have := c.smooth
  have := c.integral
  have := base_compact B
  have := H4.Generic.Cycles.Diagonal.noeth p
  have h := Hyperplane.below_images B l c (Nat.add_zero r).symm hr x
  have t := source_terms M B l c
  dsimp only at t ⊢
  let s := twisted r (c₁ B 8 l) (onSource B B l r)
  have t₂ : Todd.t2 (cap M projections B) = Hyperplane.squareTerm s :=
    t.2.trans (Hyperplane.square_eq s).symm
  rw [t.1,t₂]
  exact h.2

theorem uncut_zero (M : Models p) (hr : 4 ≤ r) :
    letI := c.smooth
    letI := c.integral
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    cuts B l (chernData M) 0 = 0 := by
  have := c.smooth
  have := c.integral
  have := base_compact B
  have := H4.Generic.Cycles.Diagonal.noeth p
  exact Hyperplane.below_zero B l c M (by omega)

theorem zero_of_over {A Z : Source p} (g : Z.Y ⟶ A.Y) (e : (g ≫ₘ A.f) = Z.f)
    (h : Line Z.Y) {n : ℕ} (ch : Fiber.Charts (A.f ≫ₘ p) g (frames h) n)
    (hn : 4 ≤ n) (M : Models p) (ls : List (Line A.Y)) (d : ℤ) :
    (raw (chernData M) Z).act d (ls.map (Line.pull g)) = 0 := by
  have : IsProper g := ch.property _ inferInstance
  cases Z with
  | mk X f =>
    dsimp only at g h e ch this ⊢
    subst f
    exact B.projective_raw_zero A (overSource (W:=A) (Y:=⟨X,g ≫ₘ A.f,by assumption⟩) g rfl) h ch M hn ls d

theorem decorated_below_zero (M : Models p) {j : ℕ} (hj : j+4 ≤ r)
    (W : Source p) (ls : List (Line W.Y)) :
    letI := c.smooth
    letI := c.integral
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    let D := chernData M
    let Y := totalSpace B W
    let f : Y.Y ⟶ W.Y := pullback.fst W.f B.f
    let g : Y.Y ⟶ B.Y := (Work.T06.square B W).f
    Work.T06.send D Y (Work.T06.act Y
      (List.replicate j (l.pull g) ++ ls.map (Line.pull f)) (fundamental D Y)) = 0 := by
  have := c.smooth
  have := c.integral
  have := base_compact B
  have := H4.Generic.Cycles.Diagonal.noeth p
  have h := cuts_decorated B W l c M ls j
  dsimp only at h ⊢
  rw [Hyperplane.below_zero B l c M hj] at h
  exact h.symm

theorem decorated_zero (M : Models p) (hr : 4 ≤ r) (W : Source p) (ls : List (Line W.Y)) :
    letI := c.smooth
    letI := c.integral
    letI := base_compact B
    letI := H4.Generic.Cycles.Diagonal.noeth p
    let D := chernData M
    let Y := totalSpace B W
    let f : Y.Y ⟶ W.Y := pullback.fst W.f B.f
    Work.T06.send D Y (Work.T06.act Y (ls.map (Line.pull f)) (fundamental D Y)) = 0 := by
  exact decorated_below_zero B l c M (j:=0) (by omega) W ls

#print axioms zero_of_over
#print axioms decorated_below_zero
#print axioms decorated_zero
#print axioms source_images
#check uncut_zero
#print axioms uncut_zero

end H4.Stacks433.EulerGeometry
end
