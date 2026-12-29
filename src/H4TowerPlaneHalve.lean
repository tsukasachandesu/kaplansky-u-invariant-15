import H4TowerPlaneStep
import H4TowerPlanePieces

/-! # 二倍の誤差にも同じ体拡大を用いる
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
open Kap15 H4.Generic.IncidenceChart H4.Work.T10 H4.Work.T10.Family
open H4.LM.BaseChange H4.Stacks433.A3 H4.Stacks433.Two.Ground
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.EightNine
open H4.Stacks433.TowerNine H4.Tower.Newton
open scoped IsMulCommutative
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1100000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F)
open H4.Work.T09 H4.Work.T17
attribute [local instance] IndexDegree.model_proper

theorem halve (s : Pairs (Kap15.coeff f) 0 7) (n : ℕ)
    {d : ℤ} {x y : CH (model f) 0} (h : letI := charZero_stage f
      Realized (proj f) d x y) :
    let j := Axes.inclusion F
    letI := charZero_stage (j.comp f)
    Twice (proj (j.comp f)) (d + ↑(2+n:ℕ))
      (baseRes f j 0 (Q f (2+n) x))
      (baseRes f j 0 (Q f (2+n) y + derivative f (2+n) x)) := by
  have := charZero_stage f
  let j := Axes.inclusion F
  have := charZero_stage (j.comp f)
  dsimp only at h ⊢
  induction h with
  | src W hd =>
    subst d
    exact source_step f s W n
  | even u =>
    obtain ⟨v,hv⟩ := (Cycles.reduce_exact 2 _).mp (partial_even f s (2+n) (by omega) u)
    rw [map_zero,map_zero,map_zero,add_zero,map_zsmul,hv,← mul_smul,map_zsmul]
    exact Twice.error _
  | @add x y z t hx hz a b =>
    rw [map_add,map_add,map_add (Q f _),map_add (derivative f _),add_add_add_comm,map_add]
    exact a.add b

theorem finite_start {d : ℤ} {x y : CH (model f) 0}
    (h : letI := charZero_stage f
         Realized (proj f) d x y) :
    let j := Family.inclusion f
    letI := charZero_stage (j.comp f)
    Realized (proj (j.comp f)) d (baseRes f j 0 x) (baseRes f j 0 y) := by
  have := charZero_stage f
  dsimp only at h ⊢
  induction h with
  | src W hd => subst d; exact source_over f _ W
  | even u => rw [map_zero,map_zsmul]; exact .even _
  | add _ _ a b => rw [map_add,map_add]; exact a.add b

#print axioms halve
#print axioms finite_start
end H4.Stacks433.Plane
end
