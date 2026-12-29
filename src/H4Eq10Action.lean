import H4EulerChern
import H4TowerDeltaTwist
import H4A5Whitney

/-! # 同じ仮想接束を三成分のすべてに使う補正作用 -/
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
open H4.LM.Truncated H4.LM.Corrected H4.Work H4.Stacks433.A3

/-- t と t² の補正を、任意の通常 Chow 類に作用させる。 -/
def phi (a : ℕ → AddMonoid.End (CH X 8)) : CH X 8 →+ Carrier X :=
  AddMonoidHom.mk' (fun x ↦ (x,Todd.t a x,Todd.t2 a x)) (by
    intro x y
    simp only [map_add,Prod.mk_add_mk])

theorem phi_map (r : CH X 8 →+ CH Y 8)
    (a : ℕ → AddMonoid.End (CH X 8)) (b : ℕ → AddMonoid.End (CH Y 8))
    (h : ∀ i z, r (a i z) = b i (r z)) (z : CH X 8) :
    T06.lift r (phi a z) = phi b (r z) :=
  Prod.ext rfl (Prod.ext (Todd.commute r a b h z).1 (Todd.commute r a b h z).2)

def S (X : Scheme.{0}) : AddMonoid.End (Carrier X) :=
  AddMonoidHom.mk' TowerDelta.shift (by
    intro x y
    simp only [TowerDelta.shift,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,zero_add])

theorem lift_shift (r : CH X 8 →+ CH Y 8) (z : Carrier X) :
    T06.lift r (S X z) = S Y (T06.lift r z) :=
  Prod.ext (map_zero _) rfl

variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]

abbrev data (p : P ⟶ Spec (.of k)) [Smooth p] := chernData (Cotangent.models p)

abbrev group (p : P ⟶ Spec (.of k)) [Smooth p] := corrected (data p).terms

variable (W : Source p)

abbrev Φ := phi (tangentAt W 8)

abbrev pushPhi := (T06.send (data p) W).comp (Φ W)

theorem phi_top : Φ W (prime 8 (genericPoint W.Y)) = fundamental (data p) W := by
  have := source_noetherian p W
  let M := Cotangent.models p
  have e : tangentAt W 8 = (data p).cap W := by
    rw [← model_action 8 M W,A4.cap_act M (Cotangent.smooth_dimensions p M)]
    rfl
  rw [Φ,e]
  rfl

theorem pushPhi_top : pushPhi W (prime 8 (genericPoint W.Y)) = (group p).gen W := by
  rw [pushPhi,AddMonoidHom.comp_apply,phi_top,T06.basic]

theorem tangent_line (L : Line W.Y) (j : ℕ) (z : CH W.Y 8) :
    c₁ W 8 L (tangentAt W 8 j z) = tangentAt W 8 j (c₁ W 8 L z) := by
  have := source_noetherian p W
  let M := Cotangent.models p
  rw [← model_action 8 M W,virtual_act_at]
  exact relative_natural (c₁ W 8 L)
    (a:=segAt 8 (M W).1) (b:=segAt 8 (M W).2)
    (c:=segAt 8 (M W).1) (d:=segAt 8 (M W).2)
    (fun _ y ↦ DFunLike.congr_fun (moment_line_at 8 _ _ W.qp L _).eq y)
    (fun _ y ↦ DFunLike.congr_fun (moment_line_at 8 _ _ W.qp L _).eq y) j z

theorem phi_power (L : Line W.Y) (n : ℕ) (z : CH W.Y 8) :
    T06.lift (c₁ W 8 L ^ n) (Φ W z) = Φ W ((c₁ W 8 L ^ n) z) := by
  refine phi_map _ _ _ ?_ _
  intro i x
  have h : Commute (c₁ W 8 L) (tangentAt W 8 i) :=
    AddMonoidHom.ext (tangent_line W L i)
  exact DFunLike.congr_fun (h.pow_left n).eq x

#print axioms phi_top
#print axioms phi_power
end H4.Stacks433.Eq10
end
