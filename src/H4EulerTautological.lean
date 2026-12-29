import H4EulerOrigin

/-!
# 一般ファイバーの部分束と商束

六段の射影閉包から定義した作用を、打ち切り前の Stacks の次数別作用と
全次数で同定する。射影束の関係式と零切断の類を同じ整数係数で得る。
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

namespace Six
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.B.TwoGeneration H4.Generic.Cycles.Frame PowerSeries
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar

/-- 全次数の逆級数をもう一度反転すれば、元の階数 6 の作用になる。 -/
theorem recover_six {X : Scheme.{0}} (U : Op X) :
    EulerGeometry.Projective.chern (R:=AddMonoid.End (CH X 0)) (quotientChern U) = rankSix U := by
  let a : ℕ → AddMonoid.End (CH X 0) := quotientChern U
  have h : a 0 = 1 := quotient_zero U
  have eq : PowerSeries.mk a = (totalSix U).invOfUnit 1 := by
    ext1 n
    rw [coeff_mk]
    rfl
  have r : PowerSeries.mk a * totalSix U = 1 := by
    rw [eq]
    exact invOfUnit_mul _ _ (constant_six U)
  have l := invOfUnit_mul (PowerSeries.mk a) 1 (EulerGeometry.Projective.constant _ h)
  have w := left_inv_eq_right_inv (M:=PowerSeries (AddMonoid.End (CH X 0))) l r
  funext i
  exact (congrArg (coeff i) w).trans (coeff_mk _ _)

/-- 共通模型上で使う普遍部分束の全 Chern 作用。 -/
abbrev tautological := classes space line 6
abbrev sub := OnFiber.chern OnFiber.Projective.sixChern

theorem moments_Q : (fun i => momAt 0 space line (6+i)) = Q := by
  funext i
  exact DFunLike.ext _ _ (fun x => (quotient_cut i x).symm)

theorem tautological_act : A3.act Gr.scalar 0 tautological = rankSix sub := by
  rw [tautological,classes_act space line charts,coeffs,moments_Q]
  exact recover_six sub

theorem tautological_rank {n : ℕ} (h : 6 < n) (d : ℤ) : tautological d n = 0 := by
  have eq : A3.act Gr.scalar 0 tautological n = A3.act Gr.scalar 0 0 n := by
    rw [tautological_act,A3.act_vanish _ _ 0 _ (fun _ => rfl),rankSix,
      if_neg (by omega),if_neg (by omega)]
  exact series_ext eq d

theorem tautological_inverse :
    Stacks.Chow.gradedRightInv (A3.six Gr.scalar tautological) = A4.segreSeries space line 6 := by
  have ht : A3.six Gr.scalar tautological = tautological := by
    funext d n
    unfold A3.six
    split
    · subst n
      exact (classes_zero space line charts d).symm
    split
    · rfl
    · exact (tautological_rank (by omega) d).symm
  rw [ht]
  exact classes_inverse space line charts

/-- 超平面の七次の関係式。定数係数が零なので 6 までの部分束作用しか現れない。 -/
theorem euler_seven (x : CH Gr.fiber 0) :
    ∑ j ∈ Finset.range 7,
      (c₁ space 0 line ^ (7-j)) (pullB space 0 (rankSix sub j x)) = 0 := by
  have h := graded_euler space line charts 0 x
  rw [show A3.act Gr.scalar 0 (classes space line 6) = _ from tautological_act,
    Finset.sum_range_succ,rankSix_seven,map_zero,map_zero,add_zero] at h
  exact h

abbrev model := Local.atStage (i:=0) (a:=H4.Work.T05.start) firstStage (by decide)

theorem origin_polynomial (x : CH Gr.fiber 0) :
    letI := model.origin_closed
    ∑ j ∈ Finset.range 7, (c₁ space 0 line ^ (6-j))
      (pullB space 0 (rankSix sub j x)) = closedPush model.origin 0 x := by
  rw [← tautological_act]
  have : Smooth model.field := Gr.smooth_fiber
  have : QuasiCompact model.field := inferInstanceAs (QuasiCompact Gr.scalar)
  exact model.origin_class space.qp 0 x

#print axioms recover_six
#print axioms tautological_act
#print axioms tautological_rank
#print axioms tautological_inverse
#print axioms euler_seven
#print axioms origin_polynomial

end Six
end H4.Stacks433.Two
end
