import H4TowerScalar

/-! # 初期の核でも第 8 行の一つだけを使う判定 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.LM.BaseChange H4.Work.T09 H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Work.T10 H4.Work.T10.Family H4.Work.T17 H4.CommonField
open H4.Stacks433.Eighth.ComplexModel
namespace H4.Stacks433.TowerScalar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
attribute [local instance] noethStage stageIntegral
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}
    {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ} {ρ : E →+* ℂ}


open H4.CommonField.Eighth H4.Stacks433.Two H4.Stacks433.Two.Ground
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
variable (τ : Symmetric.F →+* ℂ)

/-- 初期体の核は通常成分を一般ファイバーに移してから取る。 -/
def InitialZero : Prop :=
  ∀ x ∈ (Ground.group (RingHom.id K₀)).M 2, Initial.h 8 x.1 = 0 →
    Direct.read (topTests τ) 8 (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8 x.2.2) = 0

theorem initial_iff :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) (RingHom.id K₀), value (σ:=H4.CommonField.root τ) (f:=(RingHom.id K₀)) rfl x.val = 0) ↔ InitialZero τ := by
  have eq (x : Family.M₂ (@D5.terms @D5.allModels) (RingHom.id K₀)) :
      value (σ:=H4.CommonField.root τ) (f:=(RingHom.id K₀)) rfl x.val = (defect (topTests τ) (Ground.change x.val)).2.2 := by
    rw [value_raw,H4.Stacks433.Eighth.ComplexModel.defect,AddMonoidHom.comp_apply,read_initial]
    rfl
  have onKer (x : Carrier (model (RingHom.id K₀))) (h : Initial.h 8 x.1 = 0) :
      (defect (topTests τ) (Ground.change x)).2.2 =
        Direct.read (topTests τ) 8 (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8 x.2.2) := by
    rw [defect_formula,← generic_square]
    change _ + 4 * Direct.read (topTests τ) 1 (fromGeneric τ 8 (Initial.h 8 x.1)) = _
    rw [h,map_zero,map_zero,mul_zero,add_zero]
    rfl
  constructor
  · intro zero x hx h
    let y : Family.M₂ (@D5.terms @D5.allModels) (RingHom.id K₀) := ⟨x,by rw [degreeTwo_eq]; exact hx⟩
    exact (onKer x h).symm.trans ((eq y).symm.trans (zero y))
  intro zero x
  have mem : Ground.change x.val ∈ initialImage :=
    ⟨x.val,show x.val ∈ (Ground.group (RingHom.id K₀)).M 2 from (identify (D5.terms @D5.allModels (RingHom.id K₀)) x).property,rfl⟩
  rw [initialImage_eq] at mem
  obtain ⟨a,ha,b,hb,e⟩ := AddSubgroup.mem_sup.mp mem
  have z : defect (topTests τ) a = 0 := (rows_iff _).mpr (top_readings τ) ha
  rw [eq,← e,map_add,z,zero_add]
  obtain ⟨⟨u,hu,rfl⟩,h⟩ := hb
  exact (onKer u h).trans (zero u hu h)

#check initial_iff
#print axioms initial_iff
end H4.Stacks433.TowerScalar
end
