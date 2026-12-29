import H4HRRExterior

/-! # Homogeneous components of the integral class for sixfolds -/
noncomputable section
namespace H4.HRR
open PowerSeries
set_option maxHeartbeats 2600000
open Finset
universe u
namespace GradedComplete
variable {R : Type u} [CommRing R] [Algebra ℚ R] {a : R⟦X⟧}

def ch₆ {S : Type*} [Ring S] [Module ℚ S] (x : S⟦X⟧) : S⟦X⟧ :=
  virtual₆ x (alt₂ x) (alt₂ (alt₂ x))

theorem ch₆_zero (ha : coeff 0 a = 0) : coeff 0 (ch₆ a) = 0 := by
  have h := alt₂_zero ha
  have g := alt₂_zero h
  simp only [ch₆, virtual₆, map_add, map_sub, map_nsmul, convolution, sum_range_one,
    Nat.sub_zero, ha, h, g, mul_zero, nsmul_zero, zero_add, sub_zero]

theorem v_1 (ha : coeff 0 a = 0) :
    coeff 1 (ch₆ a) =
      (1230 : ℚ) • (coeff 1 a) := by
  have h := alt₂_zero ha
  have g := alt₂_zero h
  simp only [ch₆, virtual₆, map_add, map_sub, map_nsmul, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, h, g, zero_mul, mul_zero,
    add_zero, sub_zero, nsmul_zero]
  simp only [alt_1 ha,
    twice_1 ha]
  algebra

theorem v_2 (ha : coeff 0 a = 0) :
    coeff 2 (ch₆ a) =
      (1500 : ℚ) • (coeff 2 a) +
      (-225 : ℚ) • (coeff 1 a^2) := by
  have h := alt₂_zero ha
  have g := alt₂_zero h
  simp only [ch₆, virtual₆, map_add, map_sub, map_nsmul, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, h, g, zero_mul, mul_zero,
    add_zero, zero_add, sub_zero, nsmul_zero]
  simp only [alt_1 ha, alt_2 ha,
    twice_1 ha, twice_2 ha]
  algebra

theorem v_3 (ha : coeff 0 a = 0) :
    coeff 3 (ch₆ a) =
      (1974 : ℚ) • (coeff 3 a) +
      (-407 : ℚ) • (coeff 1 a * coeff 2 a) +
      (-69/2 : ℚ) • (coeff 1 a^3) := by
  have h := alt₂_zero ha
  have g := alt₂_zero h
  simp only [ch₆, virtual₆, map_add, map_sub, map_nsmul, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, h, g, zero_mul, mul_zero,
    add_zero, zero_add]
  simp only [alt_1 ha, alt_2 ha, alt_3 ha,
    twice_1 ha, twice_2 ha, twice_3 ha]
  algebra

theorem v_4 (ha : coeff 0 a = 0) :
    coeff 4 (ch₆ a) =
      (2658 : ℚ) • (coeff 4 a) +
      (-369 : ℚ) • (coeff 1 a * coeff 3 a) +
      (-211/2 : ℚ) • (coeff 2 a^2) +
      (-150 : ℚ) • (coeff 1 a^2 * coeff 2 a) +
      (223/8 : ℚ) • (coeff 1 a^4) := by
  have h := alt₂_zero ha
  have g := alt₂_zero h
  simp only [ch₆, virtual₆, map_add, map_sub, map_nsmul, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, h, g, zero_mul, mul_zero,
    add_zero, zero_add]
  simp only [alt_1 ha, alt_2 ha, alt_3 ha, alt_4 ha,
    twice_1 ha, twice_2 ha, twice_3 ha, twice_4 ha]
  algebra

theorem v_5 (ha : coeff 0 a = 0) :
    coeff 5 (ch₆ a) =
      (2970 : ℚ) • (coeff 5 a) +
      (-485 : ℚ) • (coeff 1 a * coeff 4 a) +
      (73 : ℚ) • (coeff 2 a * coeff 3 a) +
      (-195 : ℚ) • (coeff 1 a^2 * coeff 3 a) +
      (-301/2 : ℚ) • (coeff 1 a * coeff 2 a^2) +
      (195/2 : ℚ) • (coeff 1 a^3 * coeff 2 a) +
      (-7/2 : ℚ) • (coeff 1 a^5) := by
  have h := alt₂_zero ha
  have g := alt₂_zero h
  simp only [ch₆, virtual₆, map_add, map_sub, map_nsmul, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, h, g, zero_mul, mul_zero,
    add_zero, zero_add]
  simp only [alt_1 ha, alt_2 ha, alt_3 ha, alt_4 ha, alt_5 ha,
    twice_1 ha, twice_2 ha, twice_3 ha, twice_4 ha, twice_5 ha]
  algebra

theorem v_6 (ha : coeff 0 a = 0) :
    coeff 6 (ch₆ a) =
      (-630 : ℚ) • (coeff 6 a) +
      (-1485 : ℚ) • (coeff 1 a * coeff 5 a) +
      (209 : ℚ) • (coeff 2 a * coeff 4 a) +
      (9/2 : ℚ) • (coeff 3 a^2) +
      (-93 : ℚ) • (coeff 1 a^2 * coeff 4 a) +
      (15 : ℚ) • (coeff 1 a * coeff 2 a * coeff 3 a) +
      (-14 : ℚ) • (coeff 2 a^3) +
      (205/2 : ℚ) • (coeff 1 a^3 * coeff 3 a) +
      (293/4 : ℚ) • (coeff 1 a^2 * coeff 2 a^2) +
      (-99/4 : ℚ) • (coeff 1 a^4 * coeff 2 a) +
      (-3/4 : ℚ) • (coeff 1 a^6) := by
  have h := alt₂_zero ha
  have g := alt₂_zero h
  simp only [ch₆, virtual₆, map_add, map_sub, map_nsmul, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, h, g, zero_mul, mul_zero,
    add_zero, zero_add]
  simp only [alt_1 ha, alt_2 ha, alt_3 ha, alt_4 ha, alt_5 ha, alt_6 ha,
    twice_1 ha, twice_2 ha, twice_3 ha, twice_4 ha, twice_5 ha, twice_6 ha]
  algebra

#print axioms v_6

/-- Exact equality. The two Euler characteristics require no integral correction terms. -/
theorem eval₆ (ha : coeff 0 a = 0) :
    coeff 6 (ch₆ a * td a) =
      (9/2 : ℚ) • (coeff 3 a)^2 - (630 : ℚ) • coeff 6 a := by
  rw [convolution]
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_zero,
    ch₆_zero ha, zero_mul, zero_add, v_1 ha, v_2 ha, v_3 ha, v_4 ha, v_5 ha, v_6 ha,
    td_zero, td_1, td_2, td_3, td_4, td_5]
  algebra

#print axioms eval₆

end GradedComplete

end H4.HRR
end
