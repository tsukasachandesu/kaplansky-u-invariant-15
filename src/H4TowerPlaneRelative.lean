import H4TowerPlaneNormal
import H4EulerChern

/-! # 偏極関係で定まる七方向の切断の相対一次補正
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
open Cotangent H4.LM.Bertini
local infixr:80 " ≫ᵤ " => CategoryStruct.comp
variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]
    (W Z : Source p) (i : Z.Y ⟶ W.Y) [IsClosedImmersion i]
    (base : i ≫ᵤ W.f = Z.f)
    (dim : (Order.height (genericPoint W.Y)).toNat =
      (Order.height (genericPoint Z.Y)).toNat + 7)
    {L : Line W.Y} {x s : Family W.Y 7}
    (hx : ∀ a, L.IsSection (x a)) (hs : ∀ a, L.IsSection (s a))
    (gx : Spans (Homogeneous.read i x)) (eqs : Equations i s) (orth : Polar.form x s = 0)

include base dim hx hs gx eqs orth in
/-- The two first relative corrections agree after pushing in CH modulo 2. -/
theorem first_two (c : DivisorCriterion i) :
    properPush i c 2 (Todd.t (tangentAt Z 2) (prime 2 (genericPoint Z.Y))) =
      Todd.t (tangentAt W 2) (properPush i c 2 (prime 2 (genericPoint Z.Y))) := by
  have := source_noetherian p Z
  let M := Cotangent.models p
  let D := projectivize (W.f ≫ᵤ p) (Z.f ≫ᵤ p) i Z.qp
  have e : i ≫ᵤ W.f ≫ᵤ p = Z.f ≫ᵤ p := by rw [← Category.assoc,base]
  have norm := normal_seven (M W).1 (M Z).1 D e dim hx hs gx eqs orth
  have h : Todd.t (tangentAt Z 2) (prime 2 (genericPoint Z.Y)) =
      Todd.t (tangentAlong 2 W Z i) (prime 2 (genericPoint Z.Y)) := by
    rw [tangent_relative 2 M,tangentAlong,seg_relative_at,AddMonoidHom.sub_apply,
      AddMonoidHom.sub_apply,← norm]
  rw [h]
  exact (Todd.commute _ _ _ (along_push 2 W Z i base c) _).1

include base dim hx hs gx eqs orth in
/-- Keep the error inside integral CH. A later incidence may be applied to it. -/
theorem first_four (c : DivisorCriterion i) :
    ∃ u : CH W.Y 0,
      (2 : ℤ) • properPush i c 0 (Todd.t (tangentAt Z 0) (prime 0 (genericPoint Z.Y))) =
        Todd.t (tangentAt W 0) ((2 : ℤ) • properPush i c 0 (prime 0 (genericPoint Z.Y))) +
          (4 : ℤ) • u := by
  have comm (U : Source p) (z : CH U.Y 0) :
      reduce 2 (Todd.t (tangentAt U 0) z) = Todd.t (tangentAt U 2) (reduce 2 z) := by
    have := source_noetherian p U
    exact (Todd.commute (reduce 2) (tangentAt U 0) (tangentAt U 2)
      (A3.act_reduce (U.f ≫ᵤ p) 2 (A4.virtualTangent (Cotangent.models p) U)) z).1
  let a := properPush i c 0 (Todd.t (tangentAt Z 0) (prime 0 (genericPoint Z.Y)))
  let b := Todd.t (tangentAt W 0) (properPush i c 0 (prime 0 (genericPoint Z.Y)))
  have h : reduce 2 (a - b) = 0 := by
    dsimp only [a,b]
    rw [map_sub,← properPush_reduce,comm,comm,← properPush_reduce,sub_eq_zero]
    exact first_two W Z i base dim hx hs gx eqs orth c
  obtain ⟨u,hu⟩ := (reduce_exact 2 _).mp h
  refine ⟨u,?_⟩
  rw [map_zsmul]
  change (2 : ℤ) • a = (2 : ℤ) • b + (4 : ℤ) • u
  rw [sub_eq_iff_eq_add.mp hu]
  abel

#print axioms first_two
#print axioms first_four
end H4.Stacks433.Plane
end
