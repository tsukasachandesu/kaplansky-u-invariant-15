import H4EulerFive
import H4EulerEdge
import H4EulerSource
import H4D5Canonical

/-!
# 六平面の射影化での一次 Euler 式

両側で切断を比較する。超平面を一つ減らせば、射影閉包で得た
三成分の補正付き作用がそのまま普遍部分束の射影化の作用になる。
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

open H4.LM.Truncated H4.LM.Corrected H4.Stacks433.A3
open H4.Stacks433.B.TwoGeneration H4.Generic.Cycles.Frame
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
local infixr:80 " ≫ₘ " => CategoryStruct.comp

namespace Six
local instance : Smooth model.field := Gr.smooth_fiber
local instance : QuasiCompact model.field := inferInstanceAs (QuasiCompact Gr.scalar)

theorem ray_first :
    B.EulerFirst projectivization ray 5
      (B.residue 2 (by decide) (fundamental (chernData D5.genericModels) projectivization).2.1) :=
  B.source_first_all _ _ ray_charts _

theorem ray_euler (x : CH Gr.fiber 0) :
    let h := c₁ projectivization 0 ray
    let u := pullB projectivization 0
    Todd.t (tangentAt projectivization 0) (u x) =
      -u (Todd.t (R:=AddMonoid.End (CH Gr.fiber 0)) Q x) - 6 • (h^3) (u x) + 3 • (h^2) (u (Q 1 x)) +
        3 • h (u (Q 1 (Q 1 x))) - 6 • h (u (Q 2 x)) := by
  have e := source_all projectivization ray ray_charts 0 x
  dsimp only at e
  rw [segre projectivization ray ray_charts,ray_moments] at e
  exact e

theorem ray_cuts (M : Models Gr.scalar) (n : ℕ) :
    cuts space line (chernData M) (n+1) =
      cuts projectivization ray (chernData M) n :=
  model.edge_cuts space.qp M n

theorem ray_corrected (i : ℕ) :
    cuts space line (chernData D5.genericModels) (6+i) =
      cuts projectivization ray (chernData D5.genericModels) (5+i) := by
  rw [show 6+i = 5+i+1 by omega,ray_cuts]

#print axioms ray_first
#print axioms ray_euler
#print axioms ray_cuts
#print axioms ray_corrected
end Six

namespace Universal
local instance : AlgebraicGeometry.IsNoetherian plane.Y :=
  inferInstanceAs (AlgebraicGeometry.IsNoetherian Gr.scheme)
local instance : IsIntegral plane.Y := inferInstanceAs (IsIntegral Gr.scheme)
local instance : Smooth plane.field := inferInstanceAs (Smooth Gr.structureMap)
local instance : QuasiCompact plane.field := inferInstanceAs (QuasiCompact Gr.structureMap)

theorem ray_first :
    B.EulerFirst projectivization ray 5 (B.residue 2 (by decide)
      (fundamental (chernData (Cotangent.models Gr.structureMap)) projectivization).2.1) :=
  B.source_first_all _ _ ray_charts _

theorem ray_cuts (M : Models Gr.structureMap) (n : ℕ) :
    cuts space line (chernData M) (n+1) =
      cuts projectivization ray (chernData M) n :=
  plane.edge_cuts qp M n

#print axioms ray_first
#print axioms ray_cuts
end Universal

namespace Six.Steps
variable (i : I) (hi : i.val < 6)
local instance : Smooth (base i hi) := smooth_base _ _
local instance : Smooth (bundle i hi).f := (atlas i hi).smooth
local instance : GeometricallyIntegral (bundle i hi).f := (atlas i hi).integral
local instance : QuasiCompact (base i hi) := base_compact (bundle i hi)
local instance : Smooth (plane i hi).field := smooth_base _ _
local instance : Smooth (projectivization i hi).f := (ray_charts i hi).smooth
local instance : GeometricallyIntegral (projectivization i hi).f := (ray_charts i hi).integral

theorem ray_first :
    B.EulerFirst (projectivization i hi) (ray i hi) 5 (B.residue 2 (by decide)
      (fundamental (chernData (Cotangent.models (base i hi))) (projectivization i hi)).2.1) :=
  B.source_first_all _ _ (ray_charts i hi) _

theorem ray_cuts (M : Models (base i hi)) (n : ℕ) :
    cuts (bundle i hi) (hyperplane i hi) (chernData M) (n+1) =
      cuts (projectivization i hi) (ray i hi) (chernData M) n :=
  (plane i hi).edge_cuts (bundle i hi).qp M n

#print axioms ray_first
#print axioms ray_cuts
end Six.Steps

end H4.Stacks433.Two
end
