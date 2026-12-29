import H4EulerPointDegree
import H4Work09ModelIndex

/-! # 六つの商束類を積分する整数値の正規化 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.PointCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

attribute [local instance] H4.Work.T09.IndexDegree.model_proper noethStage stageIntegral rootsChar
variable {F : Type} [Field F] {f : K₀ →+* F}

abbrev degreeOn (f : K₀ →+* F) : CH (model f) 0 →+ ℤ :=
  cycleDegree (Family.proj f) (Work.T03.criterion (𝟙 _) (Family.proj f))

theorem prime_degree (x : model f) :
    degreeOn f (prime 0 x) = (residueDegree (Family.proj f) x : ℤ) :=
  (cycleDegree_single (Family.proj f) (Work.T03.criterion (𝟙 _) (Family.proj f)) x 1).trans (mul_one _)

theorem value_of_class (f : K₀ →+* F) (h : ∃ x : model f, residueDegree (Family.proj f) x = 1 ∧
    six f (prime 0 (genericPoint (model f))) = (64 : ℤ) • prime 0 x) :
    degreeOn f (six f (prime 0 (genericPoint (model f)))) = 64 := by
  obtain ⟨x,hx,e⟩ := h
  rw [e,map_zsmul,prime_degree,hx]
  norm_num

theorem closed_degree (f : K₀ →+* F) [IsAlgClosed F] :
    degreeOn f (six f (prime 0 (genericPoint (model f)))) = 64 :=
  value_of_class f (closed_class f)

theorem split_degree (f : K₀ →+* F) :
    let g := (Family.inclusion f).comp f
    degreeOn g (six g (prime 0 (genericPoint (model g)))) = 64 :=
  value_of_class _ (split_class f)

#print axioms closed_degree
#print axioms split_degree

end H4.Stacks433.Two.Ground.PointCut
end
