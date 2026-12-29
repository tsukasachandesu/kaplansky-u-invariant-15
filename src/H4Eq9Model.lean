import H4Eq9Tangent
import H4TowerPlaneModel

/-! # 式 (9)　模型の絶対接束の第三 Newton 和とその次数偶性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology Kap15
open H4.Generic.Cycles H4.LM H4.Work.T06 H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.EulerGeometry H4.Stacks433.Cotangent H4.Stacks433.Two.Ground
open H4.Stacks433.Two.Ground.PointCut H4.Stacks433.EightNine H4.Tower.Newton
open scoped IsMulCommutative
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
attribute [local instance] noethStage stageIntegral rootsChar IndexDegree.model_proper
variable {F : Type} [Field F] (f : K₀ →+* F)

/-- (TV) は基本類に限らず、任意の整数 Chow 類に作用する等式。
`PointCut.op f i` は `Q f i` を自己準同型環の元として読んだもの。 -/
theorem model_cubic : Plane.modelTerm f =
    8 * op f 1 ^ 3 - 21 * op f 1 * op f 2 + 15 * op f 3 := by
  have := charZero_stage f
  have h := cubic (projectivize (proj f) (proj f) (𝟙 _) (model_qp f)) (Plane.model_dimension f)
  have e (i : ℕ) : op f i = momAt 0 (Two.Ground.bundle f) (hyperplane f) (5+i) := by
    exact congrFun ((quotient_action f).trans (segre_action 0 _ _ (atlas f))) i
  rw [e,e,e]
  exact h

theorem model_operator : Plane.modelTerm f = applyOp f (ambientCube (elem f)) := by
  rw [model_cubic]
  rfl

/-- 分裂先で差が零なので、元の体での次数は偶数。 -/
theorem model_even (x : CH (model f) 0) : (2 : ℤ) ∣ degreeOn f (Plane.modelTerm f x) := by
  refine (Plane.split_model_test f x).mpr ?_
  simp only [model_operator,sub_self,map_zero,dvd_zero]

#check @model_cubic
#check @model_even
#print axioms model_cubic
#print axioms model_operator
#print axioms model_even
end H4.Stacks433.Eq9
end
