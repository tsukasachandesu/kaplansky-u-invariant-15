import H4IncidenceExtension
import H4EulerSpreadSame
import H4TwoTransfer

/-!
# 一般直交 Grassmann 多様体の補正類を通常の Gr 上で実現する

三成分を別々に持ち上げず、一つの補正群の元を延長してから入射束で降ろす。
-/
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

theorem parameters : Symmetric.eta ≫ₘ parameterField =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ Symmetric.F)) := by
  have uniq (f g : Spec (.of Symmetric.F) ⟶ Spec (.of ℚ)) : f = g := by
    have eq : Segre.read f = Segre.read g := Subsingleton.elim _ _
    simpa only [Segre.write_read] using congrArg Segre.write eq
  exact uniq _ _

theorem onto {d : ℤ} {x : Carrier Gr.fiber} (hx : x ∈ Two.fiberGroup.M d) :
    ∃ y ∈ (corrected (H4.Stacks433.B.canonical Gr.structureMap)).M d,
      Work.T06.lift (fiberPull 8) y = x := by
  have := parameter_smooth
  have h : toClosure ≫ₘ overQ = genericMap Gr.π ≫ₘ
      Spec.map (CommRingCat.ofHom (algebraMap ℚ Symmetric.F)) := by
    rw [← closure_triangle,parameters]
  obtain ⟨v,hv,he⟩ := Spread.group Spread.entries Spread.entries_dim h space.qp
    Symmetric.eta parameterField parameters hx
  obtain ⟨y,hy,ey⟩ := descend hv
  have eq : openChow toClosure 8 = restrictFiber 8 := Spread.open_comp _ _ _
  rw [eq] at he
  exact ⟨y,hy,ey.symm.trans he⟩

#print axioms onto

end H4.Stacks433.EulerGeometry.Envelope.Incidence
end
