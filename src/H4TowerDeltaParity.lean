import H4TowerDelta

/-! # 旗では補正次数の 32 整除、到達体では 64 整除 -/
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
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}


open H4.Work.T09.Direct Kaplansky TowerNine H4.Generic.Cycles.Low
variable (f)

theorem extra_flag (hi : IndexBound F 3 (EvenAlg (Kap15.coeff f))) (x : CH (model f) 0) :
    (32:ℤ) ∣ extra f x := by
  have e := fun j => index_measure f hi (by decide) j x
  have h12 : (32:ℤ) ∣ num f 12 x := e 12
  have h17 : (32:ℤ) ∣ num f 17 x := e 17
  have h18 : (32:ℤ) ∣ num f 18 x := e 18
  have h10 : (32:ℤ) ∣ num f 10 x := e 10
  have h16 : (32:ℤ) ∣ num f 16 x := dvd_mul_right 32 (Rational.measure f 16 x)
  rw [extra]
  omega

theorem extra_reached (hist : Reached F f) (x : CH (model f) 0) :
    (64:ℤ) ∣ extra f x := by
  have h := four_difference hist x
  have e := adjusted_mod f x
  rw [adjusted,slice_measure] at e
  omega

theorem twice_row (x : CH (model f) 0) :
    2 * reading f 8 (reduce 8 x) = 0 ↔ (128:ℤ) ∣ adjusted f x := by
  rw [reading_int,← Int.cast_ofNat (R:=ZMod 8) (n:=2),← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e := adjusted_mod f x
  norm_num only [Nat.cast_ofNat]
  omega

theorem four_row (hi : IndexBound F 3 (EvenAlg (Kap15.coeff f))) (x : CH (model f) 0) :
    4 * reading f 8 (reduce 8 x) = 0 ↔ (64:ℤ) ∣ Rational.slice f x := by
  rw [reading_int,← Int.cast_ofNat (R:=ZMod 8) (n:=4),← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e := adjusted_mod f x
  rw [adjusted] at e
  have h := extra_flag f hi x
  norm_num only [Nat.cast_ofNat]
  omega

/-- どちらの代表でも差は同じ。到達体では第二補正の法 2 の像しか使わない。 -/
theorem extra_mod_two (hist : Reached F f) (x y : CH (model f) 0)
    (eq : reduce 2 x = reduce 2 y) : extra f x % 128 = extra f y % 128 := by
  have h : reduce 2 (x - y) = 0 := by rw [map_sub,eq,sub_self]
  obtain ⟨z,hz⟩ := (reduce_exact 2 _).mp h
  have e := congrArg (fun a => PointCut.degreeOn f (Q f 8 (poly f (TopNumbers.select f 8 a)))) hz
  have mul (a b : CH (model f) 0) : poly f (a - b) = poly f a - poly f b := by
    simp only [poly,map_sub,smul_sub]
    abel
  have dbl (a : CH (model f) 0) : poly f ((2:ℤ) • a) = (2:ℤ) • poly f a := by
    simp only [poly,map_zsmul]
    abel
  simp only [map_sub,map_zsmul,mul,dbl,zsmul_eq_mul (α:=ℤ),Int.cast_id] at e
  have t := extra_reached f hist z
  rw [extra_degree] at t
  rw [extra_degree,extra_degree]
  omega

theorem same_iff (x : CH (model f) 0) :
    reading f 8 (reduce 8 x) = ninth f (reduce 8 x) ↔ (128:ℤ) ∣ extra f x := by
  rw [reading_int,ninth_reduce,← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e := adjusted_mod f x
  rw [adjusted,slice_measure] at e
  norm_num only [Nat.cast_ofNat]
  omega

#check extra_mod_two
#check same_iff
#print axioms extra_flag
#print axioms extra_reached
#print axioms twice_row
#print axioms four_row
#print axioms extra_mod_two
#print axioms same_iff
end H4.Stacks433.TowerDelta
end
