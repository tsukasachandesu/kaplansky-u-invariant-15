import H4EulerOrderedExact
import H4EulerIntegral
import H4EulerSeries

/-! # 点の二つの値を、実際の整数 Chow 群への接束作用と固有順像で計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines.PointRR
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.FlagTests H4.Stacks433.Cotangent H4.Stacks433.A3
set_option synthInstance.maxHeartbeats 100000
variable (W : Variety)

local instance noethY : AlgebraicGeometry.IsNoetherian W.Y := source_noetherian _ W

/-- 同じ W 上の射影束のモーメントが生成する可換部分環。 -/
abbrev opsRing := operatorsAt (W.f ≫ₘ (spaces 0).p) 0

instance commOps : IsMulCommutative (opsRing W) := operators_commute_at _ _

theorem tangent_mem (i : ℕ) : tangentAt W 0 i ∈ opsRing W := by
  rw [tangentAt,virtual_act_at]
  exact relative_mem (opsRing W) _ _ (series_mem_at _ 0 _ _ _) (series_mem_at _ 0 _ _ _) i

def tangent (i : ℕ) : opsRing W := ⟨_,tangent_mem W i⟩

/-- 作用素を基本類に適用し、点への順像の整数係数を取る。 -/
def integrate : opsRing W →+ ℤ where
  toFun D := genericCoeff pt (sendAt 0 W (D.val (prime 0 (genericPoint W.Y))))
  map_zero' := by
    change genericCoeff pt (sendAt 0 W 0) = 0
    rw [map_zero,map_zero]
  map_add' D E := by
    let x := prime 0 (genericPoint W.Y)
    exact (congrArg (genericCoeff pt) (map_add (sendAt 0 W) (D.val x) (E.val x))).trans
      (map_add _ _ _)

def degree₃ : ℤ := integrate W (Todd.t (tangent W))
def degree₆ : ℤ := integrate W (Todd.t2 (tangent W))

theorem point_numbers :
    number₃ W = (degree₃ W : ZMod 8) ∧ number₆ W = (degree₆ W : ZMod 8) := by
  let x := prime 0 (genericPoint W.Y)
  let b := cap (models (spaces 0).p) projections W
  have h := Todd.commute (reduce 8) (tangentAt W 0) b (cap_of_smooth (spaces 0).p W) x
  change modEight (genericCoeff pt) (sendAt 8 W (Todd.t b (reduce 8 x))) =
      (genericCoeff pt (sendAt 0 W (Todd.t (tangentAt W 0) x)) : ZMod 8) ∧
    modEight (genericCoeff pt) (sendAt 8 W (Todd.t2 b (reduce 8 x))) =
      (genericCoeff pt (sendAt 0 W (Todd.t2 (tangentAt W 0) x)) : ZMod 8)
  rw [← h.1,← h.2,sendAt,sendAt,properPush_reduce,properPush_reduce]
  exact ⟨modEight_reduce (genericCoeff pt) (sendAt 0 W (Todd.t (tangentAt W 0) x)),
    modEight_reduce (genericCoeff pt) (sendAt 0 W (Todd.t2 (tangentAt W 0) x))⟩

#check point_numbers
#print axioms tangent_mem
#print axioms point_numbers
end H4.Stacks433.EulerGeometry.Lines.PointRR
end
