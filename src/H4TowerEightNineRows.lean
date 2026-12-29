import H4EulerIndexRows
import H4FlagIndices

/-! # 旗の指数下界を第 2 行と第 8 行に適用する

H4EightNineIdeas.md §§2–3。行を実際の整数交点で読む。
指数下界 8 の場所で 64 整除を要する積を特定する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.Two.Ground.TopNumbers
open H4.Work.T09 H4.Work.T09.Direct H4.FlagTests
namespace H4.Stacks433.EightNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]

variable (f : K₀ →+* F)

theorem seven (h : IndexBound F 3 (EvenAlg (Kap15.coeff f))) (x : CH (model f) 0) :
    (4 : ℤ) ∣ Rational.measure f 7 x := by
  have e : (64 : ℤ) ∣ 16 * Rational.measure f 7 x :=
    index_measure f h (by decide) 7 x
  omega

theorem two_high (h : IndexBound F 4 (EvenAlg (Kap15.coeff f))) (x : CH (model f) 0) :
    (2 : ℤ) ∣ Rational.measure f 2 x := by
  have e : (64 : ℤ) ∣ 32 * Rational.measure f 2 x :=
    index_measure f h (by decide) 2 x
  omega

theorem row_two (x : CH (model f) 0) :
    (2 : ℤ) ∣ (splitTests f).D 2 (restriction f 0 x) -
      (Rational.measure f 2 x + Rational.measure f 5 x) := by
  rw [split_measure, show weights 2 = [(97,2),(-84,3),(2,4),(-31,5),(84,6),(-28,7)] by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem row_eight (x : CH (model f) 0) :
    (2 : ℤ) ∣ (splitTests f).D 8 (restriction f 0 x) -
      (Rational.measure f 9 x + Rational.measure f 12 x +
        Rational.measure f 17 x + Rational.measure f 18 x) := by
  rw [split_measure, show weights 8 =
    [(-32,8),(25,9),(-722,10),(1776,11),(1769,12),(-1944,13),
     (-24,14),(344,15),(-258,16),(21,17),(-771,18),(320,19)] by rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem flag_seven {g : F →+* E} (hist : Reached F f)
    (path : ChartPath F E g [16,14,12,10]) (x : CH (model (g.comp f)) 0) :
    (4 : ℤ) ∣ Rational.measure (g.comp f) 7 x :=
  seven (g.comp f) (flag_bound_of_reached hist path) x

theorem flag_two {g : F →+* E} (hist : Reached F f)
    (path : ChartPath F E g [16,14,12,10]) (x : CH (model (g.comp f)) 0) :
    (2 : ℤ) ∣ (splitTests (g.comp f)).D 2 (restriction (g.comp f) 0 x) ↔
      (2 : ℤ) ∣ Rational.measure (g.comp f) 2 x +
        (Rational.measure (g.comp f) 5 x + Rational.measure (g.comp f) 7 x) := by
  have h₇ := flag_seven f hist path x
  have h₂ := row_two (g.comp f) x
  omega

#print axioms seven
#print axioms two_high
#print axioms row_two
#print axioms row_eight
#print axioms flag_seven
#print axioms flag_two
end H4.Stacks433.EightNine
end
