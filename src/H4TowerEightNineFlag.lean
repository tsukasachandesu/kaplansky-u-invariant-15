import H4TowerEightNineRows

/-! # 二つの旗の共通体での二つの測定値

s₄ = 4 の枝では第 2 測定値を無条件に消す。
s₄ = 3 の枝でだけ最終拡大の幾何が必要になる。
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

open H4Index
variable {f : K₀ →+* F} {t : Fin 16 → F}
  [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] (d : Indices f t)

abbrev onFlag := (d.g.comp (algebraMap F (Quad t))).comp f

theorem two_at_four (he : d.s 4 = 4) (x : CH (model (onFlag d)) 0) :
    (2 : ℤ) ∣ Rational.measure (onFlag d) 2 x := by
  have e : d.j.comp (onFlag d) = (d.v.comp d.u).comp f := by
    ext z
    exact d.square (f z)
  have one := d.sRun.finish.bound
  rw [show [16,14,12,10].length = 4 by rfl,he] at one
  have h : IndexBound d.T 4 (EvenAlg (Kap15.coeff (d.j.comp (onFlag d)))) := by
    rw [e]
    exact one
  rw [← measure_map (onFlag d) d.j]
  exact two_high (d.j.comp (onFlag d)) h _

theorem flag_cases (hist : Reached F f) (x : CH (model (onFlag d)) 0) :
    let m := fun i => Rational.measure (onFlag d) i x
    let r := (splitTests (onFlag d)).D 2 (restriction (onFlag d) 0 x)
    (d.s 4 = 4 ∧ ((2 : ℤ) ∣ r ↔ 2 ∣ m 5 + m 7)) ∨
    (d.s 4 = 3 ∧ ((2 : ℤ) ∣ r ↔ 2 ∣ m 2 + (m 5 + m 7))) := by
  have iff := flag_two f hist d.kRun.path x
  rcases d.sLast with h | ⟨h,_⟩
  · refine Or.inl ⟨h,iff.trans ?_⟩
    exact dvd_add_right (two_at_four d h x)
  · exact Or.inr ⟨h,iff⟩

theorem two_number (x : CH (model f) 0) :
    ((2 : ℤ) ∣ Rational.measure f 2 x) ↔
      (64 : ℤ) ∣ numerator f [2,3,5,6,7] (TopNumbers.select f 5 x) := by
  have eq : 32 * Rational.measure f 2 x =
      numerator f [2,3,5,6,7] (TopNumbers.select f 5 x) := scaled_measure f 2 x
  omega

theorem five_seven_number (x : CH (model f) 0) :
    ((2 : ℤ) ∣ Rational.measure f 5 x + Rational.measure f 7 x) ↔
      (64 : ℤ) ∣ numerator f [0,2,3,4,6,7] (TopNumbers.select f 5 x) +
        2 * numerator f [0,0,4,5,6,7] (TopNumbers.select f 5 x) := by
  have e5 : 32 * Rational.measure f 5 x =
      numerator f [0,2,3,4,6,7] (TopNumbers.select f 5 x) := scaled_measure f 5 x
  have e7 : 16 * Rational.measure f 7 x =
      numerator f [0,0,4,5,6,7] (TopNumbers.select f 5 x) := scaled_measure f 7 x
  omega

#print axioms two_at_four
#print axioms flag_cases
#print axioms two_number
#print axioms five_seven_number
end H4.Stacks433.EightNine
end
