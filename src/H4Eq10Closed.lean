import H4Work06ToddAction
import H4Work06ToddLine
import H4EulerChern

/-! # 閉埋め込みによる順像と第一 Chern 作用の冪 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.Work

variable {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (W J : Source p) (i : J.Y ⟶ W.Y) [IsClosedImmersion i]
    (base : i ≫ₘ W.f = J.f)

include base in
theorem closed_power (L : Line W.Y) (n : ℕ) (z : CH J.Y 8) :
    closedPush i 8 ((c₁ J 8 (L.pull i) ^ n) z) = (c₁ W 8 L ^ n) (closedPush i 8 z) := by
  have := source_noetherian p W
  have := source_noetherian p J
  have qp : QuasiProjective (i ≫ₘ W.f ≫ₘ p) := by rw [← Category.assoc,base]; exact J.qp
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (first_closed L W.qp 8 i qp _).trans (congrArg (c₁ W 8 L) ih)

#print axioms closed_power
end H4.Stacks433.Eq10
end
