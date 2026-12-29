import H4TowerEightLast
import H4TowerMiddleLast

/-! # 式 (9) の旗上の通常の偶性

旗を一度選び、全サイクルについて同じ旗を使う。指数が下がる場合は
九変数との比較から得た拡大に閉点試験を移す。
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
set_option maxHeartbeats 220000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
open Kap15.H4Index
variable {f : K₀ →+* F} {t : Fin 16 → F}
  [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] {d : Indices f t} (l : d.LastChart)

include l in
theorem row_two_even (hist : Reached F f) (x : CH (model (onFlag d)) 0) :
    (2 : ℤ) ∣ (splitTests (onFlag d)).D 2 (restriction (onFlag d) 0 x) := by
  rcases d.sLast with he | ⟨he,_⟩
  · exact row_two_at_four d hist he x
  obtain ⟨K,inst,j,g,square,eight⟩ := H4.Tower.Eight.after_drop l (by omega)
  by_contra bad
  obtain ⟨_,u,_,ne⟩ := last_bad_point d j g square hist x bad
  exact ne (by exact_mod_cast eight u)

include l in
theorem measure_two_even (hist : Reached F f) (x : CH (model (onFlag d)) 0) :
    (2 : ℤ) ∣ Rational.measure (onFlag d) 2 x :=
  (flag_row_two f hist d.kRun.path x).mp (row_two_even l hist x)

include l in
theorem numerator_two_64 (hist : Reached F f) (x : CH (model (onFlag d)) 0) :
    (64 : ℤ) ∣ Rational.numerator (onFlag d) [2,3,5,6,7]
      (TopNumbers.select (onFlag d) 5 x) :=
  (two_number (f:=onFlag d) x).mp (measure_two_even l hist x)

/-- 最初の拡大の前後の道を同じ旗で比較できる。 -/
theorem even_flag (hist : Reached F f) (ht : Aniso t) :
    ∃ d : Indices f t, Nonempty d.LastChart ∧
      ∀ x : CH (model (onFlag d)) 0,
        (2 : ℤ) ∣ (splitTests (onFlag d)).D 2 (restriction (onFlag d) 0 x) := by
  obtain ⟨d,⟨l⟩⟩ := indicesWithLast hist ht
  exact ⟨d,⟨l⟩,row_two_even l hist⟩

#check even_flag
#print axioms row_two_even
#print axioms measure_two_even
#print axioms numerator_two_64
#print axioms even_flag
end H4.Stacks433.EightNine
end
