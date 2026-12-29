import H4TowerDeltaDouble
import H4TowerNineExact

/-! # 一つの整数交点で補正群の総和とその二倍を判定する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]


open Kaplansky
open H4.Generic.Cycles.Low
open H4.Work.T09.Direct TowerNine PointCut H4.Stacks433.EulerGeometry
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

/-- 通常成分を 128 倍して第 8 行と同じ分母に合わせた整数。 -/
def total (x z : CH (model f) 0) : ℤ :=
  adjusted f z + 2 * num f 0 x - 4 * num f 1 x

theorem total_low (x z : CH (model f) 0) :
    total f x z = adjusted f z + 128 * (Rational.measure f 0 x - Rational.measure f 1 x) := by
  change adjusted f z + 2 * (64 * Rational.measure f 0 x) - 4 * (32 * Rational.measure f 1 x) = _
  ring

theorem first_int (x : CH (model f) 0) :
    reading f 1 (reduce 8 x) = ↑(Rational.measure f 0 x - Rational.measure f 1 x) := by
  have e : reading f 1 (reduce 8 x) = ↑((splitTests f).D 1 (restriction f 0 x)) := by
    rw [reading,AddMonoidHom.comp_apply,restriction8,mod8_reduce,Direct.read,splitTests,
      extract_dual,modEight_reduce]
    rfl
  rw [e,split_measure,show weights 1 = [(1,0),(-1,1)] from rfl]
  simp [sub_eq_add_neg]

theorem total_iff (x z : CH (model f) 0) :
    reading f 8 (reduce 8 z) + 4 * reading f 1 (reduce 8 x) = 0 ↔
      (256:ℤ) ∣ total f x z := by
  rw [total_low,reading_int,first_int,← Int.cast_ofNat (R:=ZMod 8) (n:=4),
    ← Int.cast_mul,← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := adjusted_mod f z
  norm_num only [Nat.cast_ofNat]
  omega

theorem total_twice_iff (x z : CH (model f) 0) :
    2 * reading f 8 (reduce 8 z) = 0 ↔ (128:ℤ) ∣ total f x z := by
  rw [twice_row,total_low]
  omega

theorem adjusted_32 (x : CH (model f) 0) : (32:ℤ) ∣ adjusted f x := by
  have e := adjusted_mod f x
  omega

/-- 旗の平面の法束から生じる 4 倍は、この整数では常に消える。 -/
theorem total_cancel {a b c : ℤ} (ha : (32:ℤ) ∣ a)
    (base : (256:ℤ) ∣ 2 * b + 22 * a)
    (plane : (128:ℤ) ∣ b + 4 * c) (hc : (32:ℤ) ∣ c) :
    (128:ℤ) ∣ a := by omega

#check total_iff
#print axioms total_iff
#print axioms total_twice_iff
#print axioms adjusted_32
#print axioms total_cancel
end H4.Stacks433.TowerDelta
end
