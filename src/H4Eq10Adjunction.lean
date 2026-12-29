import H4Eq10Normal
import H4Eq10Evaluate
import H4EulerChern

/-! # 平面および指定点の逆像に対する二次までの随伴公式 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open Cotangent Plane Bertini
variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]
    (W J : Source p) (i : J.Y ⟶ W.Y) [IsClosedImmersion i]
    (base : i ≫ₘ W.f = J.f) {n : ℕ}
    (dim : W.dim = J.dim + n)
    {L : Line W.Y} {x s : Family W.Y n}
    (hx : ∀ a, L.IsSection (x a)) (hs : ∀ a, L.IsSection (s a))
    (gx : Spans (Homogeneous.read i x)) (eqs : Equations i s) (orth : Polar.form x s = 0)

include base dim hx hs gx eqs orth in
theorem adjunction (b : Bound n (c₁ J 8 (L.pull i)) (prime 8 (genericPoint J.Y))) :
    let e := prime 8 (genericPoint J.Y)
    let h := c₁ J 8 (L.pull i)
    let T := tangentAlong 8 W J i
    Todd.t (tangentAt J 8) e = Todd.t T e + 4 • (h^3) e ∧
    Todd.t2 (tangentAt J 8) e = Todd.t2 T e + 4 • Todd.t T ((h^3) e) := by
  have := source_noetherian p J
  let M := Cotangent.models p
  let D := projectivize (W.f ≫ₘ p) (J.f ≫ₘ p) i J.qp
  have e : i ≫ₘ W.f ≫ₘ p = J.f ≫ₘ p := by rw [← Category.assoc,base]
  have norm := normal_moments (M W).1 (M J).1 D J.qp e dim hx hs gx eqs orth b
  dsimp only
  rw [← model_action 8 M J,virtual_act_at]
  refine on_fundamental (segAt 8 D) (segAt 8 (M J).1) (segAt 8 (M J).2)
    (first (L.pull i) J.qp 8) _ (seg_zero_at 8 _) (seg_zero_at 8 _) b.four norm ?_
  rintro _ (((⟨a,rfl⟩ | ⟨a,rfl⟩) | ⟨a,rfl⟩) | rfl)
    _ (((⟨c,rfl⟩ | ⟨c,rfl⟩) | ⟨c,rfl⟩) | rfl) <;>
    first
    | exact Commute.refl _
    | exact series_commute_at 8 _ _ _ _ _ _ _ _
    | exact moment_line_at 8 _ _ _ _ _
    | exact (moment_line_at 8 _ _ _ _ _).symm

#print axioms adjunction
end H4.Stacks433.Eq10
end
