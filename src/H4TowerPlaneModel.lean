import H4TowerPlaneAbsolute
import H4TowerPlaneChange
import H4TowerNewtonTangent
import H4TowerNewtonTests
import H4EulerGroundEven

/-! # 模型の接束の第三 Newton 和を分裂体で読む -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.LM H4.LM.BaseChange H4.Work.T06 H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.EulerGeometry H4.Stacks433.Cotangent H4.Stacks433.Two.Ground
open H4.Stacks433.Two.Ground.PointCut H4.Stacks433.EightNine H4.Tower.Newton
open scoped IsMulCommutative
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar IndexDegree.model_proper
variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F)

/-- 余接束の射影化を比較し、模型の接束からの寄与を任意の拡大先に運ぶ。 -/
theorem modelTerm_base (j : F →+* E) (x : CH (model f) 0) :
    baseRes f j 0 (modelTerm f x) = modelTerm (j.comp f) (baseRes f j 0 x) := by
  have := charZero_stage f
  have := charZero_stage (j.comp f)
  let A := projectivize (proj f) (proj f) (𝟙 _) (model_qp f)
  let B := projectivize (proj (j.comp f)) (proj (j.comp f)) (𝟙 _) (model_qp (j.comp f))
  have pb := model_square f j rfl
  obtain ⟨c⟩ := compare_models A B pb.w (j:=modelMap f j rfl)
    (by rw [Category.id_comp,Category.comp_id]) (matched pb)
  have dim := component_height pb (genericPoint _) ⟨trivial,fun w _ h =>
    (Specializes.antisymm h (genericPoint_specializes w)).eq⟩
  exact (Todd.commute (baseRes f j 0) (segAt 0 A) (segAt 0 B) (move_seg pb A B c dim) x).1

theorem model_degree (j : F →+* E) (x : CH (model f) 0) :
    degreeOn (j.comp f) (modelTerm (j.comp f) (baseRes f j 0 x)) = degreeOn f (modelTerm f x) := by
  rw [← modelTerm_base,TopNumbers.degree_base]

/-- 五段で得た半分の選択に依存せず、元の体で模型の寄与を判定できる。 -/
theorem model_thirty_two (j : F →+* E) {x : CH (model f) 0} {u : CH (model (j.comp f)) 0}
    (e : baseRes f j 0 x = (32 : ℤ) • u) :
    (2 : ℤ) ∣ degreeOn (j.comp f) (modelTerm (j.comp f) u) ↔
    (64 : ℤ) ∣ degreeOn f (modelTerm f x) := by
  have h := model_degree f j x
  rw [e,map_zsmul,map_zsmul,smul_eq_mul] at h
  omega

/-- 分裂後の任意の整数類で、根から計算した三次多項式の値は二倍になる。 -/
theorem split_cube_even (x : CH (splitModel f) 0) :
    let g := (Family.inclusion f).comp f
    ∃ y, applyOp g (ambientCube (elem g)) x = (2 : ℤ) • y := by
  let g := (Family.inclusion f).comp f
  obtain ⟨b,hb⟩ := (reduce_exact 2 _).mp (Split.split_even f 2 (by decide) x)
  obtain ⟨c,hc⟩ := (reduce_exact 2 _).mp (Split.split_even f 3 (by decide) x)
  exact ⟨_,ambientCube_even (applyOp g) (elem g) x b c hb hc⟩

/-- 三次の比較は分裂後の一つの整数交点を法 2 で読めばよい。 -/
theorem split_model_test (x : CH (model f) 0) :
    let j := Family.inclusion f
    let g := j.comp f
    let y := baseRes f j 0 x
    (2 : ℤ) ∣ degreeOn f (modelTerm f x) ↔
    (2 : ℤ) ∣ degreeOn g (modelTerm g y - applyOp g (ambientCube (elem g)) y) := by
  let j := Family.inclusion f
  obtain ⟨b,hb⟩ := split_cube_even f (baseRes f j 0 x)
  dsimp only
  rw [map_sub,model_degree,hb,map_zsmul,smul_eq_mul]
  omega

#check modelTerm_base
#check model_thirty_two
#check split_model_test
#print axioms modelTerm_base
#print axioms model_degree
#print axioms model_thirty_two
#print axioms split_cube_even
#print axioms split_model_test
end H4.Stacks433.Plane
end
