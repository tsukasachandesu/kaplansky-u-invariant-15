import H4EulerTautological
import H4EulerStages
import H4EulerRestrict

/-!
# 六段と通常の Grassmann 多様体での零切断の公式

余分な自明直線を除いた部分束の Chern 作用も通常の Gr から
一般ファイバーへ制限できる。七次の関係式は整数係数で成り立つ。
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

namespace Universal
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.B.TwoGeneration
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar

local instance : AlgebraicGeometry.IsNoetherian plane.Y :=
  inferInstanceAs (AlgebraicGeometry.IsNoetherian Gr.scheme)
local instance : IsIntegral plane.Y := inferInstanceAs (IsIntegral Gr.scheme)
local instance : Smooth plane.field := inferInstanceAs (Smooth Gr.structureMap)
local instance : QuasiCompact plane.field := inferInstanceAs (QuasiCompact Gr.structureMap)

abbrev tautological := classes space line 6
abbrev sub := A3.act Gr.structureMap 0 tautological

theorem rank {n : ℕ} (hn : 6 < n) (d : ℤ) : tautological d n = 0 :=
  plane.rank qp hn d

theorem recovered : sub = rankSix (Moments.chern U) := plane.read_six qp

theorem quotient : quotientChern sub = U := plane.quotient qp

theorem inverse : Stacks.Chow.gradedRightInv (A3.six Gr.structureMap tautological) = series :=
  plane.inverse qp

theorem origin_polynomial (x : CH Gr.scheme 0) :
    letI := plane.origin_closed
    ∑ j ∈ Finset.range 7, (c₁ space 0 line ^ (6-j)) (pullB space 0 (sub j x)) =
      closedPush plane.origin 0 x :=
  plane.origin_class qp 0 x

theorem euler_seven (x : CH Gr.scheme 0) :
    ∑ j ∈ Finset.range 7, (c₁ space 0 line ^ (7-j)) (pullB space 0 (sub j x)) = 0 := by
  have a := graded_euler space line charts 0 x
  change ∑ j ∈ Finset.range (7+1), (c₁ space 0 line ^ (7-j)) (pullB space 0 (sub j x)) = 0 at a
  rw [Finset.sum_range_succ,show sub 7 = 0 from A3.act_vanish _ _ _ _ (rank (by decide)),
    AddMonoidHom.zero_apply,map_zero,map_zero,add_zero] at a
  exact a

theorem fiber_sub : rankSix Six.sub = rankSix (Moments.chern (A:=CH Gr.fiber 0) Q) := by
  rw [← Six.tautological_act]
  have : Smooth Six.model.field := Gr.smooth_fiber
  have : QuasiCompact Six.model.field := inferInstanceAs (QuasiCompact Gr.scalar)
  have w := Six.model.read_six Six.space.qp
  have eq : A3.act Gr.scalar 0 (A4.segreSeries Six.space Six.line 6) = Q := by
    rw [segre Six.space Six.line Six.charts]
    exact Six.moments_Q
  rw [← eq]
  exact w

/-- 商束で知られていた制限を、部分束の全次数で得る。 -/
theorem restrict_sub (n : ℕ) (x : CH Gr.scheme 0) :
    Gr.restrictCH (sub n x) = rankSix Six.sub n (Gr.restrictCH x) := by
  rw [recovered,fiber_sub]
  unfold rankSix
  split
  · rfl
  split
  · exact Moments.chern_natural Gr.restrictCH U Q restrict n x
  exact map_zero Gr.restrictCH

#print axioms inverse
#print axioms origin_polynomial
#print axioms euler_seven
#print axioms restrict_sub
end Universal

namespace Six.Steps
variable (i : I) (hi : i.val < 6)
local instance : Smooth (base i hi) := smooth_base _ _
local instance : Smooth (bundle i hi).f := (atlas i hi).smooth
local instance : GeometricallyIntegral (bundle i hi).f := (atlas i hi).integral
local instance : QuasiCompact (base i hi) := base_compact (bundle i hi)

abbrev plane := Local.atStage (i:=i) (stage i.val hi.le) hi
local instance : Smooth (plane i hi).field := smooth_base _ _
local instance : QuasiCompact (plane i hi).field := base_compact (bundle i hi)

abbrev tautological := classes (bundle i hi) (hyperplane i hi) 6

theorem rank {n : ℕ} (hn : 6 < n) (d : ℤ) : tautological i hi d n = 0 := by
  exact (plane i hi).rank (bundle i hi).qp hn d

theorem read_six :
    A3.act (base i hi) 0 (tautological i hi) = rankSix (Moments.chern (geometry i hi).data.S) := by
  rw [integral_segre]
  exact (plane i hi).read_six (bundle i hi).qp

theorem quotient :
    quotientChern (A3.act (base i hi) 0 (tautological i hi)) = (geometry i hi).data.S := by
  rw [integral_segre]
  exact (plane i hi).quotient (bundle i hi).qp

theorem origin_polynomial (x : CH (stage i.val hi.le).Y 0) :
    letI := (plane i hi).origin_closed
    let a := rankSix (Moments.chern (geometry i hi).data.S)
    ∑ j ∈ Finset.range 7, (c₁ (bundle i hi) 0 (hyperplane i hi) ^ (6-j))
      (pullB (bundle i hi) 0 (a j x)) = closedPush (plane i hi).origin 0 x := by
  rw [← read_six]
  exact (plane i hi).origin_class (bundle i hi).qp 0 x

#print axioms rank
#print axioms read_six
#print axioms quotient
#print axioms origin_polynomial
end Six.Steps

end H4.Stacks433.Two
end
