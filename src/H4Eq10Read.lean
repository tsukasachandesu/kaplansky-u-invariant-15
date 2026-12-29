import H4Eq10Indexed
import H4TowerScalar
import H4CommonRead

/-! # 同じ複素埋め込みでの三成分、交点試験、塔の値 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open Kap15 Kap15.Hilbert Kap15.PfTenKNWittSplitting
open H4.Generic H4.Generic.Cycles H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T10 H4.Work.T10.Family H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
attribute [local instance] noethStage stageIntegral
variable {F K : Type} [Field F] [Field K]
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal H4.Work.T09 H4.CommonField
open H4.Stacks433.Eighth.ComplexModel H4.Stacks433.TowerScalar
variable {E : Type} [Field E] {f : K₀ →+* F} {e : F →+* E} {g : E →+* K}
    {τ : Symmetric.F →+* ℂ} {ρ : K →+* ℂ}

variable (h : ρ.comp ((g.comp e).comp f) = H4.CommonField.root τ)
    {z : Carrier (model f)} {U : Carrier (model ((g.comp e).comp f))}
    {γ : Carrier (model (e.comp f))}
    (eq : restrictAll (baseRes f (g.comp e) 8) z =
      (2:ℤ) • U + timesV _ (restrictAll (baseRes (e.comp f) g 8) γ))

include eq in
theorem bar_transfer :
    restrictAll (toTarget (σ:=ρ.comp (g.comp e)) (f:=f) h 8) z =
      (2:ℤ) • restrictAll (toTarget h 8) U +
        timesV _ (restrictAll (toTarget (σ:=ρ.comp g) (f:=e.comp f) h 8) γ) := by
  rw [← natural (g.comp e) ρ h,eq,map_add,map_zsmul,← Eq10.restrict_v]
  apply congrArg ((2:ℤ) • restrictAll (toTarget h 8) U + ·)
  exact (natural (f:=e.comp f) g ρ h (timesV _ γ)).trans (Eq10.restrict_v _ _)

include eq in
theorem triple_transfer :
    Direct.probe (topTests τ) (restrictAll (toTarget (σ:=ρ.comp (g.comp e)) (f:=f) h 8) z) =
      (2:ℤ) • Direct.probe (topTests τ) (restrictAll (toTarget h 8) U) +
        Direct.probe (topTests τ) (timesV _
          (restrictAll (toTarget (σ:=ρ.comp g) (f:=e.comp f) h 8) γ)) := by
  rw [bar_transfer h eq,map_add,map_zsmul]

include eq in
theorem value_transfer :
    value (σ:=ρ.comp (g.comp e)) (f:=f) h z =
      2 * value h U - 2 * test (σ:=ρ.comp g) (f:=e.comp f) h 8 γ.2.1 := by
  rw [← value_base (g.comp e) h,eq,map_add,map_zsmul,← Eq10.restrict_v,zsmul_eq_mul]
  have a := (value_base (f:=e.comp f) g (ρ:=ρ) (τ:=τ) h (timesV _ γ)).trans
    (value_v (σ:=ρ.comp g) (f:=e.comp f) h γ)
  simp only [Int.cast_ofNat,sub_eq_add_neg,← neg_mul]
  exact congrArg (_ + ·) a

theorem extend_embedding (hist : Reached F f) {ds : List ℕ} (p : F →+* K)
    (path : ChartPath F K p ds) (σ : F →+* ℂ) (hs : σ.comp f = H4.CommonField.root τ) :
    ∃ ρ : K →+* ℂ, ρ.comp p = σ ∧ ρ.comp (p.comp f) = H4.CommonField.root τ := by
  have hf := countableStage hist
  have := countablePath path hf
  obtain ⟨ρ,hr⟩ := H4.CommonField.extend p σ
  exact ⟨ρ,hr,show (ρ.comp p).comp f = _ by rw [hr,hs]⟩

theorem common_embedding (hist : Reached F f) {ds : List ℕ} {p : F →+* K}
    (path : ChartPath F K p ds) :
    ∃ (τ : Symmetric.F →+* ℂ) (ρ : K →+* ℂ), ρ.comp (p.comp f) = H4.CommonField.root τ := by
  have := countableBase
  have := countablePath path (countableStage hist)
  obtain ⟨τ⟩ := H4.CommonField.generic
  obtain ⟨ρ,hρ⟩ := H4.CommonField.extend (p.comp f) (H4.CommonField.root τ)
  exact ⟨τ,ρ,hρ⟩

#print axioms bar_transfer
#print axioms triple_transfer
#print axioms value_transfer
#print axioms common_embedding
end H4.Stacks433.Eq10
end
