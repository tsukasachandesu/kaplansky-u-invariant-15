import H4Eq10Action
import H4Eq10Closed
import H4Eq10Adjunction

/-! # 平面の成分と指定点の補正順像 -/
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
open H4.LM.Truncated H4.LM.Corrected H4.Work Plane Bertini

variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]
    (W J : Source p) (i : J.Y ⟶ W.Y) [IsClosedImmersion i]
    (base : i ≫ₘ W.f = J.f)

include base in
theorem send_closed (z : Carrier J.Y) :
    T06.send (data p) W (T06.lift (closedPush i 8) z) = T06.send (data p) J z := by
  have cp : properPush (i ≫ₘ W.f)
      ((divisorCriterion_closed i).comp _ _ ((data p).descend W)) 8 =
      properPush J.f ((data p).descend J) 8 := by simp only [base]
  rw [properPush_comp i W.f (divisorCriterion_closed i) ((data p).descend W),
    properPush_eq_closedPush i] at cp
  unfold T06.send
  rw [← cp]
  rfl

include base in
theorem along_phi (z : CH J.Y 8) :
    T06.lift (closedPush i 8) (phi (tangentAlong 8 W J i) z) = Φ W (closedPush i 8 z) := by
  have h := phi_map (properPush i (divisorCriterion_closed i) 8) _ _
    (along_push 8 W J i base (divisorCriterion_closed i)) z
  rw [properPush_eq_closedPush] at h
  exact h

/-- 成分分解を選ぶ前に定義される加法写像。 -/
def sliceImage (L : Line W.Y) : CH W.Y 8 →+ Carrier P :=
  pushPhi W + 4 • ((S P).comp ((pushPhi W).comp (c₁ W 8 L ^ 3)))

variable {n : ℕ} (dim : W.dim = J.dim + n)
    {L : Line W.Y} {x s : Family W.Y n}
    (hx : ∀ a, L.IsSection (x a)) (hs : ∀ a, L.IsSection (s a))
    (gx : Spans (Homogeneous.read i x)) (eqs : Equations i s) (orth : Polar.form x s = 0)

include base dim hx hs gx eqs orth in
theorem slice_gen (b : Bound n (c₁ J 8 (L.pull i)) (prime 8 (genericPoint J.Y))) :
    sliceImage W L (prime 8 (i (genericPoint J.Y))) = (group p).gen J := by
  let z := prime 8 (genericPoint J.Y)
  let h := c₁ J 8 (L.pull i)
  let T := tangentAlong 8 W J i
  have adj := adjunction W J i base dim hx hs gx eqs orth b
  have a : Φ J z = phi T z + 4 • S J.Y (phi T ((h^3) z)) := by
    change (z,Todd.t (tangentAt J 8) z,Todd.t2 (tangentAt J 8) z) =
      (z,Todd.t T z,Todd.t2 T z) + 4 • ((0 : CH J.Y 8),(h^3) z,Todd.t T ((h^3) z))
    rw [Prod.smul_mk,Prod.smul_mk,smul_zero,Prod.mk_add_mk,Prod.mk_add_mk,add_zero]
    exact Prod.ext rfl (Prod.ext adj.1 adj.2)
  have hp : closedPush i 8 z = prime 8 (i (genericPoint J.Y)) := closedPush_single i 8 _ 1
  rw [← pushPhi_top, pushPhi,AddMonoidHom.comp_apply,a,← send_closed W J i base,map_add,
    map_nsmul,lift_shift,along_phi W J i base,along_phi W J i base,hp]
  dsimp only [h]
  rw [closed_power W J i base,hp,map_add,map_nsmul]
  unfold T06.send
  rw [lift_shift]
  rfl

include base dim hx hs gx eqs orth in
theorem point_gen (hn : n = 14) (b : c₁ J 8 (L.pull i) (prime 8 (genericPoint J.Y)) = 0) :
    pushPhi W (prime 8 (i (genericPoint J.Y))) = (group p).gen J := by
  have hp : closedPush i 8 (prime 8 (genericPoint J.Y)) = prime 8 (i (genericPoint J.Y)) :=
    closedPush_single i 8 _ 1
  have z : (c₁ W 8 L ^ 3) (prime 8 (i (genericPoint J.Y))) = 0 := by
    rw [← hp,← closed_power W J i base,pow_succ]
    change closedPush i 8 ((c₁ J 8 _ ^ 2) (c₁ J 8 (L.pull i) _)) = _
    rw [b,map_zero,map_zero]
  rw [← slice_gen W J i base dim hx hs gx eqs orth (.inr ⟨hn,b⟩)]
  change _ = pushPhi W _ + 4 • S P (pushPhi W ((c₁ W 8 L ^ 3) _))
  rw [z,map_zero,map_zero,smul_zero,add_zero]

theorem slice_formula (Z : CH W.Y 8) :
    sliceImage W L Z = pushPhi W Z + (12:ℤ) • S P (pushPhi W ((c₁ W 8 L ^ 3) Z)) := by
  have eight (x : Carrier P) : (8:ℤ) • x = 0 :=
    Prod.ext (multiple_zero 8 x.1) (Prod.ext (multiple_zero 8 x.2.1) (multiple_zero 8 x.2.2))
  have eq (x : Carrier P) : (12:ℤ) • x = (4:ℕ) • x := by
    calc
      _ = (4:ℕ) • x + (8:ℤ) • x := by abel
      _ = _ := by rw [eight,add_zero]
  rw [eq]
  rfl

#print axioms slice_formula
#print axioms slice_gen
#print axioms point_gen
end H4.Stacks433.Eq10
end
