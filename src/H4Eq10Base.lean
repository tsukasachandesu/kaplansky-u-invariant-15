import H4Eq10Change
import H4Eq10Twist
import H4Work10ChernBundle

/-! # 体拡大した全逆像への補正順像と補正切断 -/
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
open Kap15 H4.LM.Truncated H4.Work H4.Work.T10 H4.Work.T10.Family H4.LM.BaseChange
attribute [local instance] noethStage stageIntegral

private theorem corrected_power (r : CH X 8 →+ CH Y 8)
    (a : AddMonoid.End (CH X 8)) (b : AddMonoid.End (CH Y 8))
    (h : ∀ x, r (a x) = b (r x)) (n : ℕ) (z : Carrier X) :
    T06.lift r ((T06.H a ^ n) z) = (T06.H b ^ n) (T06.lift r z) := by
  have pow (m : ℕ) (x : CH X 8) : r ((a^m) x) = (b^m) (r x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ']
      exact (h _).trans (congrArg b ih)
  have step (w : Carrier X) : T06.lift r (T06.H a w) = T06.H b (T06.lift r w) := by
    change (r (a w.1),r (a w.2.1 + (a^4) w.1),
      r (a w.2.2 + (a^4) w.2.1 + 4 • (a^7) w.1)) =
      (b (r w.1),b (r w.2.1) + (b^4) (r w.1),
        b (r w.2.2) + (b^4) (r w.2.1) + 4 • (b^7) (r w.1))
    simp only [map_add,map_nsmul,h,pow]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (step _).trans (congrArg (T06.H b) ih)

variable {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E]
    (f : K₀ →+* F) (j : F →+* E) (W : Source (proj f)) (W' : Source (proj (j.comp f)))
    {u : W'.Y ⟶ W.Y} (sq : IsPullback u W'.f W.f (modelMap f j rfl))

theorem base_send (z : Carrier W.Y) :
    letI := source_noetherian (proj f) W
    letI := source_noetherian (proj (j.comp f)) W'
    let r := onChow u 8 (principal_of_field (sq.paste_vert (model_square f j rfl)) 8)
    restrictAll (baseRes f j 8) (T06.send (data _) W z) =
      T06.send (data _) W' (T06.lift r z) := by
  have a := move_push f j W W' sq
  exact Prod.ext (a z.1) (Prod.ext (a z.2.1) (a z.2.2))

theorem base_fundamental :
    letI := source_noetherian (proj f) W
    letI := source_noetherian (proj (j.comp f)) W'
    let r := onChow u 8 (principal_of_field (sq.paste_vert (model_square f j rfl)) 8)
    T06.lift r (fundamental (data _) W) = fundamental (data _) W' := by
  have := source_noetherian (proj f) W
  have := source_noetherian (proj (j.comp f)) W'
  dsimp only
  rw [← phi_top,← phi_top,Φ,Φ,phi_map _ _ _ (move_tangent f j W W' sq),
    field_unit (sq.paste_vert (model_square f j rfl))]

include sq in
theorem base_gen :
    restrictAll (baseRes f j 8) ((group (proj f)).gen W) = (group (proj (j.comp f))).gen W' := by
  change restrictAll _ ((corrected (data _).terms).gen W) = (corrected (data _).terms).gen W'
  rw [← T06.basic,← T06.basic,base_send f j W W' sq,base_fundamental f j W W' sq]

include sq in
theorem base_cut (L : Line W.Y) :
    restrictAll (baseRes f j 8) (cut W L) = cut W' (L.pull u) := by
  have := source_noetherian (proj f) W
  have := source_noetherian (proj (j.comp f)) W'
  have pb := sq.paste_vert (model_square f j rfl)
  let r := onChow u 8 (principal_of_field pb 8)
  have line (x : CH W.Y 8) : r (c₁ W 8 L x) = c₁ W' 8 (L.pull u) (r x) :=
    field_line pb W.qp W'.qp L 8 x
  rw [cut,cut,base_send f j W W' sq,corrected_power _ _ _ line,base_fundamental f j W W' sq]

#print axioms base_gen
#print axioms base_cut
end H4.Stacks433.Eq10
end
