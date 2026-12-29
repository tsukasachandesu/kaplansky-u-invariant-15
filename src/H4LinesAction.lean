import H4LinesEquation
import H4EulerSpreadBundle
import H4EulerSpreadRestriction
import H4EulerBase

/-! # 独立六直線上で超平面と可換な普遍部分束の Chern 作用 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines.Rays
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.Stacks433.Two

attribute [local instance] smooth_root gi_root

abbrev above := crossed B (tower 6)
abbrev lens := line.pull (across B (tower 6))
abbrev overD := Spread.bundle above (inclusion six)
  (φ:=RingHom.id ℚ) (t:=baseD six) (over_rat _ _) (qpD six)
abbrev chartRay := Spread.top above (inclusion six)
  (φ:=RingHom.id ℚ) (t:=baseD six) (over_rat _ _) (qpD six)

abbrev localQ (k : ℕ) := momAt 0 overD (lens.pull chartRay) (5+k)
abbrev localC (k : ℕ) := rankSix (Moments.chern localQ) k

theorem span_Q (k : ℕ) (x : CH Gr.scheme 0) :
    spanPull six 0 (Universal.U k x) = localQ k (spanPull six 0 x) := by
  have t : Universal.U k = momAt 0 B line (5+k) := congrFun Universal.ray_moments.symm k
  have sq : IsPullback chartRay overD.f above.f (inclusion six) := .of_hasPullback _ _
  change openChow (inclusion six) 0 (pull 0 6 (Universal.U k x)) =
    localQ k (openChow (inclusion six) 0 (pull 0 6 x))
  rw [t,pull_flat,pull_flat,
    moment_pull_at 0 (g:=root 6) (q:=ground 6) rfl B above line (across_square B (tower 6))]
  exact Spread.moment_open above overD sq lens 0 _ _

theorem span_C (k : ℕ) (x : CH Gr.scheme 0) :
    spanPull six 0 (C k x) = localC k (spanPull six 0 x) := by
  by_cases h : k = 0
  · subst k; rfl
  rw [C,Universal.recovered,localC,rankSix,rankSix,rankSix,if_neg h,if_neg h]
  by_cases hk : k ≤ 6
  · simp only [if_pos hk,if_neg h]
    exact Moments.chern_natural _ _ _ span_Q k x
  simp [hk,h]

abbrev cutD (i : Fin 6) := coordOp (qpD six) (j six ≫ₘ six.proj i) 0

theorem Q_commute (i : Fin 6) (k : ℕ) (x : CH (D six) 0) :
    cutD i (localQ k x) = localQ k (cutD i x) := by
  have := source_noetherian _ overD
  let l := Work.T04.asLine (Work.T04.Hyperplane.bundle (j six ≫ₘ six.proj i))
  have a : cutD i = Work.T06.first l (qpD six) 0 :=
    (Work.T04.first_asLine _ _ _).symm
  let g := c₁ overD 0 (l.pull overD.f)
  let h := c₁ overD 0 (lens.pull chartRay)
  have com : Commute g (h^(5+k)) :=
    (Work.T06.first_commute overD.qp 0 _ _).pow_right _
  rw [a]
  change Work.T06.first l (qpD six) 0 (sendAt 0 overD ((h ^ (5+k)) (pullB overD 0 x))) =
    sendAt 0 overD ((h ^ (5+k)) (pullB overD 0 (Work.T06.first l (qpD six) 0 x)))
  have e := send_power 0 overD (qpD six) l 1 ((h ^ (5+k)) (pullB overD 0 x))
  rw [pow_one,pow_one] at e
  rw [← e,Euler.pull_first]
  exact congrArg (sendAt 0 overD) (DFunLike.congr_fun com.eq _)

theorem C_commute (i : Fin 6) (k : ℕ) (x : CH (D six) 0) :
    cutD i (localC k x) = localC k (cutD i x) := by
  rw [localC,rankSix]
  split
  · rfl
  split
  · exact Moments.chern_natural _ _ _ (Q_commute i) k x
  exact map_zero _

#print axioms span_Q
#print axioms span_C
#print axioms C_commute
end H4.Stacks433.EulerGeometry.Lines.Rays
end
