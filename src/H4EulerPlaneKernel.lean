import H4EulerPlaneCompare
import H4LinesPointRR

/-! # 初期体での二合同式の不成立から点への非整数値を取り出す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM hiding Z
open H4.LM.Truncated
open H4.Work.T09.GrNumbers.Ordered
open scoped Classical
namespace H4.Stacks433.EulerGeometry.Lines
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
open H4.Work.T09 (row)
open H4.Work.T09.GrNumbers H4.LM.Corrected
open H4.Work.T09.Seed (seedGroup)
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal H4.LM.IAS
open H4.Work.T10 H4.Work.T10.Family H4.Work.T09 H4.LM.BaseChange
open H4.CommonField H4.Stacks433.Eighth.ComplexModel
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Two.Ground.TopNumbers
open H4.Generic.Cycles.Low H4.Stacks433.EulerGeometry.Lines.Rays Envelope.Incidence
local notation "ιₕ" => RingHom.id Kap15.K₀

variable (τ : Symmetric.F →+* ℂ)

open PointRR

/-- 核の元一つの二つの読み取りを同じ六直線の類で実現する。 -/
theorem kernel_profile {x : Carrier (model ιₕ)} (hx : x ∈ (Two.Ground.group ιₕ).M 2)
    (hz : Initial.h 8 x.1 = 0) :
    ∃ y : grGroup.M 2, fiberPull 8 y.val.1 = 0 ∧
      fiberPull 8 y.val.2.1 = Initial.h 8 x.2.1 ∧
      fiberPull 8 y.val.2.2 = Initial.h 8 x.2.2 ∧
      ((Direct.read (topTests τ) 2 (baseRes ιₕ (H4.CommonField.root τ) 8 x.2.1)).val % 4 = 0 ∧
        Direct.read (topTests τ) 8 (baseRes ιₕ (H4.CommonField.root τ) 8 x.2.2) = 0 ↔
        profile (productMap y).val ∈ seedGroup) := by
  obtain ⟨y,h,f,g,p,u,w,hr,e⟩ := kernel_rows τ hx hz
  refine ⟨y,h,f,g,?_⟩
  rw [discrepancy_zero,AddMonoidHom.zero_apply,zero_add] at e
  have read (i : Fin 20) (z : CH (model ιₕ) 8) :
      Direct.read (topTests τ) i (baseRes ιₕ (H4.CommonField.root τ) 8 z) =
        Direct.read (splitTests ιₕ) i (Work.T10.Family.restriction ιₕ 8 z) :=
    read_closed ιₕ (H4.CommonField.root τ) i z
  rw [read,read,mem_seed_iff,hr.profile_eq,← e]
  exact (show ∀ a b : ZMod 8, (a.val % 4 = 0 ∧ b = 0) ↔
    ((0,2*a,b) : Triple) = 0 by decide) _ _

#check kernel_profile
#print axioms kernel_profile

/-- 反例は三次元か六次元の滑らかな射影多様体での積分の非整数性を伴う。 -/
theorem initial_failure :
    ¬ (∀ x : Family.M₂ (@D5.terms @D5.allModels) ιₕ,
      H4.CommonField.raw (@D5.terms @D5.allModels) (topTests τ)
        (σ:=H4.CommonField.root τ) rfl x ∈ seedGroup) →
      (∃ W : Variety, W.dim = 3 ∧ ¬ integralValue (integral₃ W)) ∨
      (∃ W : Variety, W.dim = 6 ∧ ¬ integralValue (integral₆ W)) := by
  rw [top_criterion]
  intro bad
  obtain ⟨x,h⟩ := not_forall.mp bad
  obtain ⟨hx,h⟩ := Classical.not_imp.mp h
  obtain ⟨hz,h⟩ := Classical.not_imp.mp h
  obtain ⟨y,_,_,_,eq⟩ := kernel_profile τ hx hz
  rcases witness (x:=(productMap y).val) (productMap y).property (mt eq.mpr h) with
    ⟨W,hd,ne⟩ | ⟨W,hd,ne⟩
  · exact .inl ⟨W,hd,mt (point_iff W).1.mpr ne⟩
  · exact .inr ⟨W,hd,mt (point_iff W).2.mpr ne⟩

#check initial_failure
#print axioms initial_failure
end H4.Stacks433.EulerGeometry.Lines
end
