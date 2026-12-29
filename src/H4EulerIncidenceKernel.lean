import H4EulerIncidenceGroup
import H4EulerInitialLift

/-! # 初期体の核で二つの補正を同時に持ち上げる -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Envelope.Incidence
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
open H4.LM
variable {X Y T : Scheme.{0}}
open H4.Generic.Cycles H4.Generic.Cycles.Low H4.Generic.Cycles.Product
open H4.LM.Truncated H4.LM.IAS H4.Work.T06
open H4.Work.T10.Family
local notation "ι₀" => RingHom.id Kap15.K₀

theorem initial {x : Carrier (model ι₀)} (hx : x ∈ (Two.Ground.group ι₀).M 2) :
    ∃ y ∈ (corrected (H4.Stacks433.B.canonical Gr.structureMap)).M 2,
      Work.T06.lift (fiberPull 8) y = Two.Ground.change x := by
  have h : Two.Ground.change x ∈ Two.Ground.initialImage := ⟨x,hx,rfl⟩
  exact onto (Two.Ground.initialImage_le h)

theorem kernel {x : Carrier (model ι₀)} (hx : x ∈ (Two.Ground.group ι₀).M 2)
    (hz : Initial.h 8 x.1 = 0) :
    ∃ y ∈ (corrected (H4.Stacks433.B.canonical Gr.structureMap)).M 2,
      fiberPull 8 y.1 = 0 ∧ fiberPull 8 y.2.1 = Initial.h 8 x.2.1 ∧
        fiberPull 8 y.2.2 = Initial.h 8 x.2.2 := by
  obtain ⟨y,hy,e⟩ := initial hx
  exact ⟨y,hy,(congrArg Prod.fst e).trans hz,congrArg (fun z => z.2.1) e,
    congrArg (fun z => z.2.2) e⟩

#print axioms initial
#print axioms kernel

end H4.Stacks433.EulerGeometry.Envelope.Incidence
end
