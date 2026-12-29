import H4TowerDeltaKernel
import H4TowerDeltaSource

/-! # 式 (8) の核の値を二種類の整数で判定する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]


open Kaplansky
open H4.Generic.Cycles.Low
open H4.Work.T09.Direct TowerNine PointCut H4.Stacks433.EulerGeometry
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

local notation "TT" => D5.terms @D5.allModels f
local notation "CC" => corrected (D5.terms @D5.allModels f)
local notation "RR" => resolve f

/-- 解消を一つ固定してよい。通常成分は差を取ると消える。 -/
def secondNumber (W : Source (proj f)) : ℤ :=
  adjusted f (properPush W.f (Work.T03.descend _ W) 0 (secondClass f W))

def differenceNumber (W : Source (proj f)) : ℤ :=
  secondNumber f W - W.degree * secondNumber f ((resolve f).model W.image)

private theorem number_mod (W : Source (proj f)) :
    ∃ n : ℤ, reading f 8 (TT W).2 = (n : ZMod 8) ∧
      secondNumber f W % 256 = (32 * n) % 256 := by
  rw [← (corrections f W).2,reading_int]
  exact ⟨_,rfl,adjusted_mod f _⟩

theorem difference_test (k : ℤ) (W : Source (proj f)) :
    (k : ZMod 8) * reading f 8 ((CC).gen W - W.degree • (CC).gen ((RR).model W.image)).2.2 = 0 ↔
      (256:ℤ) ∣ k * differenceNumber f W := by
  let V := (resolve f).model W.image
  obtain ⟨a,ha,ea⟩ := number_mod f W
  obtain ⟨b,hb,eb⟩ := number_mod f V
  change (k : ZMod 8) * reading f 8 ((TT W).2 - W.degree • (TT V).2) = 0 ↔
    (256:ℤ) ∣ k * (secondNumber f W - W.degree * secondNumber f V)
  rw [map_sub,map_zsmul,ha,hb,zsmul_eq_mul,← Int.cast_mul,← Int.cast_sub,← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num only [Nat.cast_ofNat]
  have h₁ : (256:ℤ) ∣ secondNumber f W - 32*a := by omega
  have h₂ : (256:ℤ) ∣ secondNumber f V - 32*b := by omega
  have e := dvd_mul_of_dvd_right (dvd_sub h₁ (dvd_mul_of_dvd_right h₂ W.degree)) k
  rw [show k * (secondNumber f W - 32*a - W.degree * (secondNumber f V - 32*b)) =
    k * (secondNumber f W - W.degree * secondNumber f V) - 32*(k*(a-W.degree*b)) by ring] at e
  omega

/-- k = 1 は一般ファイバー、k = 2 は旗に使う。
有理同値の全関係式にわたる量化も、補正類の三成分の等式も必要ない。 -/
theorem kernel_numbers (k : ℤ) :
    (∀ y : Family.M₂ (@D5.terms @D5.allModels) f, y.val.1 = 0 →
      (k : ZMod 8) * reading f 8 y.val.2.2 = 0) ↔
    (∀ γ ∈ (CC).M 5, (k : ZMod 8) * (2 * reading f 8 γ.2.1) = 0) ∧
    (∀ W : Source (proj f), Corrected.codim W = 2 → B.gap W ≤ 6 →
      (256:ℤ) ∣ k * differenceNumber f W) := by
  have := charZero_stage f
  let b : Carrier (model f) →+ ZMod 8 :=
    AddMonoidHom.mk' (fun x => (k : ZMod 8) * reading f 8 x.2.2)
      (by intros; simp [mul_add])
  have ker : (∀ y : Family.M₂ (@D5.terms @D5.allModels) f, y.val.1 = 0 →
        (k : ZMod 8) * reading f 8 y.val.2.2 = 0) ↔
      ((CC).M 2).toAddSubgroup ⊓ (reduction TT).red.ker ≤ b.ker := by
    constructor
    · intro all x hx
      exact all ((identify TT).symm ⟨x,hx.1⟩) hx.2
    intro incl y hy
    exact incl (show y.val ∈ ((CC).M 2).toAddSubgroup ⊓ (reduction TT).red.ker from
      ⟨(identify TT y).property,hy⟩)
  have gen : ((CC).M 2).toAddSubgroup ⊓ (reduction TT).red.ker =
      (CC).multiples 2 ⊔ AddSubgroup.closure {z | ∃ W : Source (proj f), Corrected.codim W = 2 ∧
        B.gap W ≤ 6 ∧ z = (CC).gen W - W.degree • (CC).gen ((RR).model W.image)} :=
    canonical_kernel (resolve f) 2
  rw [ker,gen,sup_le_iff,AddSubgroup.closure_le]
  have v (γ : Carrier (model f)) : (CC).v γ ∈ b.ker ↔
      (k : ZMod 8) * (2 * reading f 8 γ.2.1) = 0 := by
    change (k : ZMod 8) * reading f 8 ((-2:ℤ) • γ.2.1) = 0 ↔ _
    simp [map_zsmul,zsmul_eq_mul]
  apply and_congr
  · constructor
    · exact fun a γ hγ => (v γ).mp (a ⟨γ,hγ,rfl⟩)
    · rintro a _ ⟨γ,hγ,rfl⟩
      exact (v γ).mpr (a γ hγ)
  · constructor
    · exact fun a W hW hg => (difference_test f k W).mp (a ⟨W,hW,hg,rfl⟩)
    · rintro a _ ⟨W,hW,hg,rfl⟩
      exact (difference_test f k W).mpr (a W hW hg)

#check kernel_numbers
#print axioms difference_test
#print axioms kernel_numbers
end H4.Stacks433.TowerDelta
end
