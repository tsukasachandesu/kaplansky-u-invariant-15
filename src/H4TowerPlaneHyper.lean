import H4TowerPlanePair

/-! # Bertini の補正切断公式を整数係数の二成分に戻す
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
local infixr:80 " ≫ᵤ₀ " => CategoryStruct.comp
variable (W : Source p) (L : Line W.Y) (n : ℕ)

def eightPower : CH P 8 :=
  ((Work.T06.raw (chernData (Cotangent.models p)) W).act
    (Corrected.codim W + n) (List.replicate n L)).2.1

theorem eight_power : reduce 8 (powerFirst W L n) = eightPower W L n := by
  have := source_noetherian p W
  let M := Cotangent.models p
  let D := chernData M
  let z := prime 0 (genericPoint W.Y)
  let b := c₁ W 8 L
  let d := tangentAt W 8
  have hu := (Todd.commute (reduce 8) (tangentAt W 0) (tangentAt W 8)
    (A3.act_reduce (W.f ≫ᵤ₀ p) 8 (A4.virtualTangent M W)) z).1
  have e : tangentAt W 8 = D.cap W := by
    rw [← model_action 8 M W,A4.cap_act M (smooth_dimensions p M)]
    rfl
  rw [eightPower,Work.T06.act_eq,List.length_replicate,if_pos rfl,
    Work.T06.act,List.map_replicate,List.prod_replicate,Two.Cuts.cut_power]
  change reduce 8 (sendAt 0 W ((c₁ W 0 L ^ n) (Todd.t (tangentAt W 0) z) +
      n • (c₁ W 0 L ^ (n+3)) z)) =
    sendAt 8 W ((b ^ n) (Todd.t (D.cap W) (reduce 8 z)) +
      n • (b ^ (n+3)) (reduce 8 z))
  rw [← e,sendAt,← properPush_reduce,map_add,map_nsmul,power_reduce_at,power_reduce_at,hu]

theorem eight_step {ds : Pieces p W} (cut : LM.Cut p W L ds)
    {cs : List (Component p W)} (hc : ds = cs.map fun c => ⟨c.D,Line.pull c.i⟩) :
    reduce 8 (powerFirst W L (n+1)) =
      reduce 8 ((cs.map fun c => powerFirst c.D (L.pull c.i) n).sum) := by
  let M := Cotangent.models p
  have sec : Corrected.Raw.Sections (Work.T06.raw (chernData M)) :=
    Work.T06.sections _ (Work.T06.whitney M projections
      (fun U => Work.T03.norm_formula p U.f) (Work.T03.curve_degree p) (A5.normal_whitney M))
  rw [eight_power,eightPower,List.replicate_succ,sec _ _ cut,hc,List.map_map]
  let second : Carrier P →+ CH P 8 := AddMonoidHom.mk' (fun t => t.2.1) (fun _ _ => rfl)
  change second _ = _
  rw [AddMonoidHom.map_list_sum,AddMonoidHom.map_list_sum,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  change ((Work.T06.raw (chernData _) c.D).act _ ((List.replicate n L).map (Line.pull c.i))).2.1 =
    reduce 8 (powerFirst c.D (L.pull c.i) n)
  have gr : Corrected.codim c.D + n = Corrected.codim W + ↑(n+1 : ℕ) := by
    have := c.codim
    unfold Corrected.codim
    omega
  rw [List.map_replicate,eight_power,eightPower,gr]

#print axioms eight_power
#print axioms eight_step
end H4.Stacks433.Plane
end
