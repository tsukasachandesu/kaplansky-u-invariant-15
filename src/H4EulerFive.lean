import H4EulerRays
import H4EulerTautRestrict

/-!
# 六平面の射影化による実際の六次関係

射影閉包の先頭座標を除いた射影 5 空間束上で、既存の部分束の作用と
商束の作用を使う。通常の Grassmann 多様体と六段の旗にも同じ表示を与える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
open H4.Generic H4.Generic.IncidenceChart H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open H4.Stacks433.B.TwoGeneration H4.Generic.Cycles.Frame
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
local infixr:80 " ≫ₘ " => CategoryStruct.comp

namespace Six
local instance : Smooth model.field := Gr.smooth_fiber
local instance : QuasiCompact model.field := inferInstanceAs (QuasiCompact Gr.scalar)

/-- 一般ファイバーの普遍部分束を直線の規約で射影化する。 -/
abbrev projectivization : Source Gr.scalar := model.raySource space.qp
abbrev ray : Line projectivization.Y := model.rayLine

theorem ray_charts : Fiber.Charts Gr.scalar projectivization.f (frames ray) 5 :=
  model.ray_charts

instance : Smooth projectivization.f := ray_charts.smooth
instance : GeometricallyIntegral projectivization.f := ray_charts.integral

theorem ray_classes : classes projectivization ray 5 = tautological :=
  model.ray_classes space.qp

theorem ray_segre : A4.segreSeries projectivization ray 5 = A4.segreSeries space line 6 :=
  model.ray_segre space.qp

theorem euler_six : EulerSix projectivization ray sub := by
  intro x
  rw [← tautological_act]
  exact model.ray_euler space.qp 0 x

theorem projective_relation : ProjectiveRelation sub (pullB projectivization 0)
    (sendAt 0 projectivization) (c₁ projectivization 0 ray) := by
  have h := normalized_at 0 projectivization ray ray_charts.fibers
  exact ⟨h.1,h.2,euler_six⟩

theorem ray_moments : (fun j => momAt 0 projectivization ray (5+j)) = Q := by
  funext j
  exact DFunLike.ext _ _ (Work.T06.segre _ _ _ _ projective_relation j)

#print axioms ray_charts
#print axioms ray_segre
#print axioms ray_classes
#print axioms euler_six
#print axioms projective_relation
#print axioms ray_moments
end Six

namespace Universal
local instance : AlgebraicGeometry.IsNoetherian plane.Y :=
  inferInstanceAs (AlgebraicGeometry.IsNoetherian Gr.scheme)
local instance : IsIntegral plane.Y := inferInstanceAs (IsIntegral Gr.scheme)
local instance : Smooth plane.field := inferInstanceAs (Smooth Gr.structureMap)
local instance : QuasiCompact plane.field := inferInstanceAs (QuasiCompact Gr.structureMap)

abbrev projectivization : Source Gr.structureMap := plane.raySource qp
abbrev ray : Line projectivization.Y := plane.rayLine

theorem ray_charts : Fiber.Charts Gr.structureMap projectivization.f (frames ray) 5 :=
  plane.ray_charts

instance : Smooth projectivization.f := ray_charts.smooth
instance : GeometricallyIntegral projectivization.f := ray_charts.integral

theorem ray_segre : A4.segreSeries projectivization ray 5 = series := plane.ray_segre qp

theorem ray_classes : classes projectivization ray 5 = tautological := plane.ray_classes qp

theorem euler_six : EulerSix projectivization ray sub := plane.ray_six qp

theorem ray_moments : (fun j => momAt 0 projectivization ray (5+j)) = U := by
  rw [U,← ray_segre,segre projectivization ray ray_charts]

#print axioms ray_segre
#print axioms ray_classes
#print axioms euler_six
#print axioms ray_moments
end Universal

namespace Six.Steps
variable (i : I) (hi : i.val < 6)
local instance : Smooth (base i hi) := smooth_base _ _
local instance : Smooth (bundle i hi).f := (atlas i hi).smooth
local instance : GeometricallyIntegral (bundle i hi).f := (atlas i hi).integral
local instance : QuasiCompact (base i hi) := base_compact (bundle i hi)
local instance : Smooth (plane i hi).field := smooth_base _ _
local instance : QuasiCompact (plane i hi).field := base_compact (bundle i hi)

abbrev projectivization : Source (base i hi) := (plane i hi).raySource (bundle i hi).qp
abbrev ray : Line (projectivization i hi).Y := (plane i hi).rayLine

theorem ray_charts :
    Fiber.Charts (base i hi) (projectivization i hi).f (frames (ray i hi)) 5 :=
  (plane i hi).ray_charts

local instance : Smooth (projectivization i hi).f := (ray_charts i hi).smooth
local instance : GeometricallyIntegral (projectivization i hi).f := (ray_charts i hi).integral

theorem ray_classes :
    classes (projectivization i hi) (ray i hi) 5 = tautological i hi :=
  (plane i hi).ray_classes (bundle i hi).qp

theorem euler_six :
    EulerSix (projectivization i hi) (ray i hi) (Moments.chern (geometry i hi).data.S) := by
  intro x
  rw [← read_six]
  exact (plane i hi).ray_euler (bundle i hi).qp 0 x

theorem ray_moments :
    (fun j => momAt 0 (projectivization i hi) (ray i hi) (5+j)) = (geometry i hi).data.S := by
  rw [integral_segre,← segre _ _ (ray_charts i hi)]
  exact congrArg (A3.act (base i hi) 0) ((plane i hi).ray_segre (bundle i hi).qp)

#print axioms ray_classes
#print axioms euler_six
#print axioms ray_moments
end Six.Steps

end H4.Stacks433.Two
end
