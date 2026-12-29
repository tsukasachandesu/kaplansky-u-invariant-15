import H4EulerOrderedExact
import H4LinesFromGr
import H4EulerTopCoordinates

/-! # 通常の Gr の同じ元に対する六直線の読み取りと旗の体の読み取り -/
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
set_option maxHeartbeats 390000
variable {n : ℕ} {d : ℤ} {p u w : Coeff}
open H4.Work.T09 (row)
open H4.Work.T09.GrNumbers H4.LM.Corrected
open H4.Work.T09.Seed (seedGroup)
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal H4.LM.IAS
open H4.Work.T10.Family H4.Work.T09 H4.LM.BaseChange
open H4.CommonField H4.Stacks433.Eighth.ComplexModel
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Two.Ground.TopNumbers
open H4.Generic.Cycles.Low H4.Stacks433.EulerGeometry.Lines.Rays Envelope.Incidence
local notation "ι₀" => RingHom.id Kap15.K₀

def productMap : grGroup.M 2 →+ (classes six).M 2 :=
  (corrected_comparison six).symm.toAddMonoidHom.comp
    { toFun := fun y => ⟨_, span_mem six y.property⟩
      map_zero' := Subtype.ext (map_zero (Work.T06.lift (spanPull six 8)))
      map_add' := fun x y => Subtype.ext (map_add (Work.T06.lift (spanPull six 8)) x.val y.val) }

theorem product_eq (y : grGroup.M 2) :
    Work.T06.lift (openChow (j six) 8) (productMap y).val =
      Work.T06.lift (spanPull six 8) y.val :=
  extend_restrict ⟨_,span_mem six y.property⟩

theorem product_unique {y : grGroup.M 2} {z : Carrier six.Y} (hz : z ∈ (classes six).M 2)
    (he : Work.T06.lift (openChow (j six) 8) z = Work.T06.lift (spanPull six 8) y.val) :
    (productMap y).val = z :=
  (to_product y.property).unique ⟨(productMap y).property,product_eq y⟩ ⟨hz,he⟩

def productRead : grGroup.M 2 →+ Triple :=
  profile.comp (((classes six).M 2).subtype.toAddMonoidHom.comp productMap)

variable (τ : Symmetric.F →+* ℂ)

def flagRead : Carrier Gr.scheme →+ Triple :=
  Direct.after (topTests τ) ((fromGeneric τ 8).comp (fiberPull 8))

theorem flag_at_kernel {x : Carrier (model ι₀)} {y : Carrier Gr.scheme}
    (h : fiberPull 8 y.1 = 0) (f : fiberPull 8 y.2.1 = Initial.h 8 x.2.1)
    (g : fiberPull 8 y.2.2 = Initial.h 8 x.2.2) :
    obstruction (flagRead τ y) =
      (0,2 * Direct.read (splitTests ι₀) 2 (Work.T10.Family.restriction ι₀ 8 x.2.1),
        Direct.read (splitTests ι₀) 8 (Work.T10.Family.restriction ι₀ 8 x.2.2)) := by
  let r := (fromGeneric τ 8).comp (fiberPull 8)
  change obstruction (row (Direct.read (topTests τ) 0 (r y.1))
    (Direct.read (topTests τ) 1 (r y.1)) (Direct.read (topTests τ) 2 (r y.2.1))
    (Direct.read (topTests τ) 8 (r y.2.2))) = _
  simp only [obstruction_row,r,AddMonoidHom.comp_apply,h,f,g,generic_square,
    map_zero,sub_zero,mul_zero,add_zero]
  exact Prod.ext rfl (Prod.ext
    (congrArg (2 * ·) (read_closed ι₀ (H4.CommonField.root τ) 2 x.2.1))
    (read_closed ι₀ (H4.CommonField.root τ) 8 x.2.2))

#print axioms product_unique
#print axioms flag_at_kernel

end H4.Stacks433.EulerGeometry.Lines
end
