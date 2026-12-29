import H4TowerPlaneHalf
import H4EulerCutPush

/-! # 射影束で二成分を底の同じ源へ押し下げる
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
local infixr:80 " ≫ᵥ₂ " => CategoryStruct.comp
variable (W : Source p) (V : Source (W.f ≫ᵥ₂ p)) (L : Line V.Y)

theorem send_composite (z : CH V.Y 0) :
    sendAt 0 (composite W V) z = sendAt 0 W (sendAt 0 V z) :=
  DFunLike.congr_fun (properPush_comp V.f W.f (Work.T03.descend _ V)
    (Work.T03.descend _ W) 0) z

theorem series_tangent [Smooth V.f] [GeometricallyIntegral V.f] (r i : ℕ) (x : CH W.Y 0) :
    letI := source_noetherian p W
    let a := seriesAt 0 V L r
    a i (Todd.t (tangentAt W 0) x) = Todd.t (tangentAt W 0) (a i x) := by
  have := source_noetherian p W
  let M := Cotangent.models p
  let h := seriesAt 0 V L r i
  have go (A : Source (W.f ≫ᵥ₂ p)) [Smooth A.f] [GeometricallyIntegral A.f]
      (l : Line A.Y) (t j : ℕ) (y : CH W.Y 0) :
      h (seriesAt 0 A l t j y) = seriesAt 0 A l t j (h y) :=
    DFunLike.congr_fun (series_commute_at 0 V A L l r t i j).eq y
  dsimp only
  rw [← model_action 0 M W,virtual_act_at]
  exact (Todd.commute h _ _ (relative_natural h (go _ _ _) (go _ _ _)) x).1

variable {r : ℕ} (c : Fiber.Charts (W.f ≫ᵥ₂ p) V.f (frames L) r)
include c in
theorem series_pair (i : ℕ) :
    letI := source_noetherian p W
    letI := c.smooth
    letI := c.integral
    let a := seriesAt 0 V L r
    let z := prime 0 (genericPoint W.Y)
    let D := composite W V
    powerTop D L (r+i) = sendAt 0 W (a i z) ∧
      sendAt 0 D ((c₁ D 0 L ^ (r+i))
          (Todd.t (tangentAt D 0) (prime 0 (genericPoint D.Y)))) =
        sendAt 0 W (a i (Todd.t (tangentAt W 0) z) + tangentTerm r a i z) := by
  have := source_noetherian p W
  have := source_noetherian _ V
  have := c.smooth
  have := c.integral
  let D := composite W V
  have := source_noetherian p D
  let z := prime 0 (genericPoint W.Y)
  have top : pullB V 0 z = prime 0 (genericPoint V.Y) := flatPull_top V.f 0
  have same : c₁ D 0 L = c₁ V 0 L := same_first_at 0 D.qp V.qp L
  have pair := total_push 0 W V L c (r+i) z
  dsimp only at pair ⊢
  rw [power_top,cubic_top,segre_action 0 V L c,top] at pair
  rw [powerTop,(tangent_move 0 (composite W V) L (r+i) _).1,
    send_composite,send_composite,same,series_tangent]
  exact ⟨congrArg (sendAt 0 W) pair.1,congrArg (sendAt 0 W) pair.2.1⟩

#print axioms send_composite
#print axioms series_tangent
#print axioms series_pair
end H4.Stacks433.Plane
end
