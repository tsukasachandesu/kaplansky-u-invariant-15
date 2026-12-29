import H4EulerEdge
import H4EulerFields
import H4EulerSource
import H4D3Moments
import H4Work05Projective

/-!
# 初期体上の六平面とその射影化

初期の直交 Grassmann 多様体がもつ普遍部分束から一つの射影束を作る。
その局所座標、六次式、一次補正の式はいずれもこの束の定理である。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.Work.T05 H4.Work.T06 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

local instance : AlgebraicGeometry.IsNoetherian Gr.ground := Diagonal.noeth Gr.groundMap
local instance : IsIntegral Gr.ground := integral_ground

def planeOn {K : Type} [Field K] {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y]
    [IsIntegral Y] (p : Y ⟶ Spec (.of K)) (g : Y ⟶ Gr.scheme) : Six.Local.Plane K where
  X := pullback g Taut.bundle
  Y := Y
  field := p
  ground := g
  π := pullback.fst _ _
  vector := pullback.snd _ _
  square := .of_hasPullback _ _
  noeth := Diagonal.noeth (pullback.fst g Taut.bundle)
  reduced := by
    have := Taut.rank.integral
    have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian
      (pullback.fst g Taut.bundle)
    infer_instance

abbrev plane := planeOn Gr.groundMap Gr.groundPlane

local instance : AlgebraicGeometry.IsNoetherian plane.Y := Diagonal.noeth Gr.groundMap
local instance : IsIntegral plane.Y := integral_ground
local instance : Smooth plane.field := Gr.smooth_ground
local instance : QuasiCompact plane.field := Gr.compact_ground

theorem qp : QuasiProjective (plane.projective ≫ₘ Gr.groundMap) := by
  obtain ⟨d,f,hf,eq⟩ := projectiveAmbient_of_qp Gr.groundMap Work.T05.Plucker.ground_qp 15
  exact ⟨d,plane.embed.imageι ≫ₘ f,inferInstance,by rw [Category.assoc,eq]; rfl⟩

abbrev closure : Source Gr.groundMap := plane.source qp
abbrev hyper : Line closure.Y := plane.hyper
abbrev space : Source Gr.groundMap := plane.raySource qp
abbrev line : Line space.Y := plane.rayLine

theorem closure_charts : Fiber.Charts Gr.groundMap closure.f (frames hyper) 6 := plane.charts
theorem charts : Fiber.Charts Gr.groundMap space.f (frames line) 5 := plane.ray_charts

instance : Smooth closure.f := closure_charts.smooth
instance : GeometricallyIntegral closure.f := closure_charts.integral
instance : Smooth space.f := charts.smooth
instance : GeometricallyIntegral space.f := charts.integral

abbrev total := classes closure hyper 6
abbrev sub : Op Gr.ground := A3.act Gr.groundMap 0 total
abbrev quotient : Op Gr.ground := A3.act Gr.groundMap 0 (A4.segreSeries space line 5)

theorem ray_classes : classes space line 5 = total := plane.ray_classes qp

theorem euler_six : EulerSix space line sub := plane.ray_six qp

theorem quotient_eq : quotient = quotientChern sub := by
  rw [sub,← ray_classes]
  exact (graded_quotient space line charts).symm

theorem first :
    B.EulerFirst space line 5 (B.residue 2 (by decide)
      (fundamental (chernData (Cotangent.models Gr.groundMap)) space).2.1) :=
  B.source_first_all _ _ charts _

theorem closure_first :
    B.EulerFirst closure hyper 6 (B.residue 2 (by decide)
      (fundamental (chernData (Cotangent.models Gr.groundMap)) closure).2.1) :=
  B.source_first_all _ _ closure_charts _

theorem cut_eq (M : Models Gr.groundMap) (n : ℕ) :
    cuts closure hyper (chernData M) (n+1) = cuts space line (chernData M) n :=
  plane.edge_cuts qp M n

def operators : Operators (B.canonical Gr.groundMap) quotient :=
  projective_operators space line charts

#print axioms qp
#print axioms charts
#print axioms euler_six
#print axioms quotient_eq
#print axioms first
#print axioms closure_first
#print axioms cut_eq
#print axioms operators

theorem affine_chart : ChartFive space := charts.five

theorem relation : ProjectiveRelation sub (pullB space 0) (sendAt 0 space) (c₁ space 0 line) :=
  Fiber.relation _ _ charts total euler_six

#print axioms affine_chart
#print axioms relation

end H4.Stacks433.Two.Ground
end
