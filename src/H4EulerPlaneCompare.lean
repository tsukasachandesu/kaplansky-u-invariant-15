import H4EulerPlaneWords
import H4LinesWordSpan
import H4EulerOrderedKernel

/-! # 初期体の比較で現れる旗と六直線の差の消滅 -/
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

variable (τ : Symmetric.F →+* ℂ)
open H4.CommonField.Eighth

theorem flag_product (y : grGroup.M 2) : flagRead τ y.val = productRead y := by
  obtain ⟨a,ha,b,hb,c,hc,e,f⟩ := product_polynomials y
  have h₂ := agreement_span τ (Or.inl rfl) (Grass.generated 2 ha)
  have h₅ := agreement_span τ (Or.inr (.inl rfl)) (Grass.generated 5 hb)
  have h₈ := agreement_span τ (Or.inr (.inr rfl)) (Grass.generated 8 hc)
  rw [e,f]
  let r := (fromGeneric τ 8).comp (fiberPull 8)
  have compare (x : CH Gr.scheme 0) : r (reduce 8 x) = reduce 8 (specializeGr τ x) := by
    rw [AddMonoidHom.comp_apply,fiber_reduce]
    exact specialize_reduce τ x
  change row (Direct.read (topTests τ) 0 (r (reduce 8 a)))
    (Direct.read (topTests τ) 1 (r (reduce 8 a)))
    (Direct.read (topTests τ) 2 (r (reduce 8 b)))
    (Direct.read (topTests τ) 8 (r (reduce 8 c))) = _
  simp only [compare]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) (congrArg₂ (· + ·) h₂ h₅) h₈).trans ?_)
  · simp [readAt,row]
    constructor <;> abel
  · simp [surveyAt,survey,row]
    constructor <;> abel

theorem discrepancy_zero : discrepancy τ = 0 := by
  apply AddMonoidHom.ext
  intro y
  change obstruction (flagRead τ y.val - productRead y) = 0
  rw [flag_product,sub_self,map_zero]

#check flag_product
#check discrepancy_zero
#print axioms flag_product
#print axioms discrepancy_zero

end H4.Stacks433.EulerGeometry.Lines
end
