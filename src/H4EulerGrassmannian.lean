import H4EulerSixAtlas
import H4EulerPlucker
import H4EulerSource

/-!
# 通常の Gr(6,15) の普遍部分束に対する Euler 式

一般ファイバーと同じ射影閉包で、整数の Segre 作用と法 8 の補正作用を作る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open H4.LM H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.Two.Universal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open Six.Local H4.LM.Truncated H4.LM.Corrected

def plane : Plane ℚ where
  X := Taut.total
  Y := Gr.scheme
  field := Gr.structureMap
  ground := 𝟙 _
  π := Taut.bundle
  vector := 𝟙 _
  square := .of_vert_isIso ⟨by rw [Category.comp_id,Category.id_comp]⟩
  noeth := noeth Taut.bundle
  reduced := by
    have := Taut.rank.integral
    have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian Taut.bundle
    infer_instance

abbrev π : plane.closure ⟶ Gr.scheme := plane.projective
abbrev O1 : Cycles.Frames plane.closure := plane.O1
abbrev line : Line plane.closure := Work.T04.asLine O1

theorem charts : Fiber.Charts Gr.structureMap π (frames line) 6 :=
  plane.charts

instance smooth : Smooth π := charts.smooth
instance integral : GeometricallyIntegral π := charts.integral
instance proper : IsProper π := charts.property _ (properProjectiveMap ℚ 6)
instance noetherian : AlgebraicGeometry.IsNoetherian plane.closure := noeth π

theorem qp : QuasiProjective (π ≫ₘ Gr.structureMap) := by
  obtain ⟨d,f,hf,eq⟩ := projectiveAmbient_of_qp Gr.structureMap Two.Plucker.qp 15
  exact ⟨d,plane.embed.imageι ≫ₘ f,inferInstance,by rw [Category.assoc,eq]; rfl⟩

def space : Source Gr.structureMap where
  Y := plane.closure
  f := π
  integral := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian π
  qp := qp

instance : Smooth space.f := smooth
instance : GeometricallyIntegral space.f := integral

/-- 通常の有理数体上の Gr での一次 Euler 式。 -/
theorem first :
    B.EulerFirst space line 6 (B.residue 2 (by decide)
      (fundamental (chernData (Cotangent.models Gr.structureMap)) space).2.1) :=
  B.source_first_all space line charts (Cotangent.models _)

abbrev series := A4.segreSeries space line 6
abbrev U := A3.act Gr.structureMap 0 series

def operators : Operators (B.canonical Gr.structureMap) U :=
  EulerGeometry.projective_operators space line charts

theorem cut (i : ℕ) (x : CH Gr.scheme 0) :
    U i x = properPush π (Work.T03.descend _ space) 0
      ((Work.T04.first O1 0 qp ^ (6+i)) (pullB space 0 x)) := by
  have := source_noetherian _ space
  unfold U series
  rw [A4.segre_act space line (Fiber.relative_dim space line charts),A4.moments,A3.hyper_eq,
    c₁,line,Work.T04.first_asLine]
  rfl

#print axioms qp
#print axioms charts
#check first
#print axioms first
#check operators
#print axioms operators
#print axioms cut

end H4.Stacks433.Two.Universal
end
