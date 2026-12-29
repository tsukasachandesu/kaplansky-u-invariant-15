import H4EulerOrderedRead

/-! # 初期体の核から二つの行、通常の Gr、点上の特性数を結ぶ -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM hiding Z
open H4.LM.Truncated
open H4.Work.T09.GrNumbers.Ordered
open scoped Classical
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Lines
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
variable {n : ℕ} {d : ℤ} {p u w : Coeff}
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

/-- 初期体の核上で、二つの行を六直線の係数に移す。
    差を測るのは同じ通常の Gr の類から来る二つの加法写像である。 -/
def discrepancy (τ : Symmetric.F →+* ℂ) : grGroup.M 2 →+ Triple :=
  obstruction.comp ((flagRead τ).comp (grGroup.M 2).subtype.toAddMonoidHom - productRead)

theorem kernel_rows {x : Carrier (model ιₕ)} (hx : x ∈ (Two.Ground.group ιₕ).M 2)
    (hz : Initial.h 8 x.1 = 0) :
    ∃ y : grGroup.M 2, fiberPull 8 y.val.1 = 0 ∧
      fiberPull 8 y.val.2.1 = Initial.h 8 x.2.1 ∧
      fiberPull 8 y.val.2.2 = Initial.h 8 x.2.2 ∧
      ∃ p u w : Coeff, Records (n:=6) 2 (productMap y).val p u w ∧
        (0,2 * Direct.read (splitTests ιₕ) 2 (Work.T10.Family.restriction ιₕ 8 x.2.1),
          Direct.read (splitTests ιₕ) 8 (Work.T10.Family.restriction ιₕ 8 x.2.2)) =
            discrepancy τ y + obstruction (result p u w) := by
  obtain ⟨y,hy,h,f,g,z,hz,e,p,u,w,hrec⟩ := kernel_expansion hx hz
  let a : grGroup.M 2 := ⟨y,hy⟩
  have he : (productMap a).val = z := product_unique (y:=a) hz e
  have hpr : productRead a = result p u w := (congrArg profile he).trans hrec.profile_eq
  refine ⟨a,h,f,g,p,u,w,he.symm ▸ hrec,?_⟩
  rw [← flag_at_kernel τ h f g,← hpr]
  change obstruction (flagRead τ y) = obstruction (flagRead τ y - productRead a) + _
  rw [map_sub,sub_add_cancel]

#print axioms kernel_rows

end H4.Stacks433.EulerGeometry.Lines
end
