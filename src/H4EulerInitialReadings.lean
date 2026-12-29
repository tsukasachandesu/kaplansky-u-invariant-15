import H4EulerTarget
import H4EulerRows

/-!
# 初期体での三つの合同式を有限個の積と通常成分の核に分ける

初期模型上の補正群の像を使う。一般ファイバー上の全ての補正類が
初期体から来ることは必要ない。六つの数値条件は初期体でも必要になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Work.T10 H4.Work.T10.Family
open H4.CommonField H4.CommonField.Eighth
open H4.Stacks433.Two H4.Stacks433.Two.Ground
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 260000
attribute [local instance] noethStage stageIntegral
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar

variable {τ : Symmetric.F →+* ℂ} (b : Direct.Tests (Target τ))

/-- 共通模型へ直接移した三成分と、一般ファイバーを経由した三成分は同じ。 -/
theorem read_initial (x : Carrier (model (RingHom.id K₀))) :
    Direct.after b (fromGeneric τ 8) (Ground.change x) =
      Direct.after b (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8) x := by
  exact congrArg (Direct.probe b) (Ground.generic_triple τ x)

theorem initial_seed_iff :
    ((Ground.group (RingHom.id K₀)).M 2).toAddSubgroup ≤
        seedGroup.comap (Direct.after b (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8)) ↔
      initialImage ≤ seedGroup.comap (Direct.after b (fromGeneric τ 8)) := by
  constructor
  · intro h x hx
    obtain ⟨z,hz,rfl⟩ := hx
    rw [AddSubgroup.mem_comap,read_initial]
    exact h hz
  intro h x hx
  rw [AddSubgroup.mem_comap,← read_initial]
  exact h ⟨_,hx,rfl⟩

/-- 全ての試験表に対し、初期体の像だけを使った必要十分条件。 -/
theorem initial_readings :
    ((Ground.group (RingHom.id K₀)).M 2).toAddSubgroup ≤
        seedGroup.comap (Direct.after b (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8)) ↔
      readings b ∧ ∀ x ∈ initialImage, x.1 = 0 →
        2 * Direct.read b 2 (fromGeneric τ 8 x.2.1) = 0 ∧
        Direct.read b 8 (fromGeneric τ 8 x.2.2) = 0 := by
  rw [initial_seed_iff]
  nth_rw 1 [initialImage_eq]
  rw [sup_le_iff,seed_iff]
  apply and_congr_right
  intro _
  have e (x : Carrier Gr.fiber) (h : x.1 = 0) :
      x ∈ seedGroup.comap (Direct.after b (fromGeneric τ 8)) ↔
      2 * Direct.read b 2 (fromGeneric τ 8 x.2.1) = 0 ∧
        Direct.read b 8 (fromGeneric τ 8 x.2.2) = 0 := by
    rw [AddSubgroup.mem_comap,mem_seed_iff]
    change defect b x = 0 ↔ _
    rw [defect_formula]
    change (4 * Direct.read b 0 (fromGeneric τ 8 x.1),
      2 * (Direct.read b 2 (fromGeneric τ 8 x.2.1) - Direct.read b 0 (fromGeneric τ 8 x.1)),
      Direct.read b 8 (fromGeneric τ 8 x.2.2) + 4 * Direct.read b 1 (fromGeneric τ 8 x.1)) = 0 ↔ _
    simp only [h,map_zero,mul_zero,sub_zero,add_zero,Prod.mk_eq_zero,true_and]
  constructor
  · intro h x hx hx₀
    exact (e x hx₀).mp (h ⟨hx,hx₀⟩)
  intro h x hx
  exact (e x hx.2).mpr (h x hx.1 hx.2)

theorem initial_four (x : Carrier (model (RingHom.id K₀)))
    (h : x ∈ (Ground.group (RingHom.id K₀)).M 2) :
    Direct.after b (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8) ((4 : ℤ) • x) ∈ seedGroup := by
  rw [← read_initial,mem_seed_iff,show Ground.change ((4 : ℤ) • x) = _ from map_zsmul Ground.change (4 : ℤ) x]
  exact defect_four b (initialImage_le ⟨x,h,rfl⟩)

/-- 体ごとの基底を選ばず、初期段の raw をそのまま判定する。 -/
theorem initial_raw_iff :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) (RingHom.id K₀),
      H4.CommonField.raw (@D5.terms @D5.allModels) b (σ:=H4.CommonField.root τ) rfl x ∈ seedGroup) ↔
      readings b ∧ ∀ x ∈ initialImage, x.1 = 0 →
        2 * Direct.read b 2 (fromGeneric τ 8 x.2.1) = 0 ∧
        Direct.read b 8 (fromGeneric τ 8 x.2.2) = 0 := by
  rw [← initial_readings]
  constructor
  · intro h z hz
    exact h ⟨z,by rw [degreeTwo_eq]; exact hz⟩
  intro h x
  exact h (show x.val ∈ (Ground.group (RingHom.id K₀)).M 2 from
    (identify (D5.terms @D5.allModels (RingHom.id K₀)) x).property)

#print axioms initial_raw_iff

#print axioms read_initial
#print axioms initial_seed_iff
#print axioms initial_readings
#print axioms initial_four

/-- 初期体上で試験する形。通常成分だけを一般ファイバーに移して零かを調べる。 -/
theorem initial_criterion :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) (RingHom.id K₀),
      H4.CommonField.raw (@D5.terms @D5.allModels) b (σ:=H4.CommonField.root τ) rfl x ∈ seedGroup) ↔
      readings b ∧ ∀ x ∈ (Ground.group (RingHom.id K₀)).M 2, Initial.h 8 x.1 = 0 →
        2 * Direct.read b 2 (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8 x.2.1) = 0 ∧
        Direct.read b 8 (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8 x.2.2) = 0 := by
  rw [initial_raw_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx e
    rw [← generic_square,← generic_square]
    exact h (Ground.change x) ⟨_,hx,rfl⟩ e
  rintro h _ ⟨x,hx,rfl⟩ e
  have w := h x hx e
  rw [← generic_square,← generic_square] at w
  exact w

#print axioms initial_criterion

end H4.Stacks433.Eighth.ComplexModel
end
