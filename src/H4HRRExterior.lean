import H4HRRVirtual
/-! # Homogeneous components of two successive exterior squares -/
noncomputable section
namespace H4.HRR
open PowerSeries
set_option maxHeartbeats 880000
open Finset
universe u
namespace GradedComplete
variable {R : Type u} [CommRing R] [Algebra ℚ R] {a : R⟦X⟧}

theorem alt_1 (ha : coeff 0 a = 0) :
    coeff 1 (alt₂ a) =
      (-1 : ℚ) • (coeff 1 a) := by
  simp only [alt₂, coeff_smul, map_sub, coeff_scale, doubleWeight, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, zero_mul,
    mul_zero, add_zero]
  algebra

theorem alt_2 (ha : coeff 0 a = 0) :
    coeff 2 (alt₂ a) =
      (-2 : ℚ) • (coeff 2 a) +
      (1/2 : ℚ) • (coeff 1 a^2) := by
  simp only [alt₂, coeff_smul, map_sub, coeff_scale, doubleWeight, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, zero_mul,
    mul_zero, zero_add, add_zero]
  algebra

theorem alt_3 (ha : coeff 0 a = 0) :
    coeff 3 (alt₂ a) =
      (-4 : ℚ) • (coeff 3 a) +
      (1 : ℚ) • (coeff 1 a * coeff 2 a) := by
  simp only [alt₂, coeff_smul, map_sub, coeff_scale, doubleWeight, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, zero_mul,
    mul_zero, zero_add, add_zero]
  algebra

theorem alt_4 (ha : coeff 0 a = 0) :
    coeff 4 (alt₂ a) =
      (-8 : ℚ) • (coeff 4 a) +
      (1 : ℚ) • (coeff 1 a * coeff 3 a) +
      (1/2 : ℚ) • (coeff 2 a^2) := by
  simp only [alt₂, coeff_smul, map_sub, coeff_scale, doubleWeight, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, zero_mul,
    mul_zero, zero_add, add_zero]
  algebra

theorem alt_5 (ha : coeff 0 a = 0) :
    coeff 5 (alt₂ a) =
      (-16 : ℚ) • (coeff 5 a) +
      (1 : ℚ) • (coeff 1 a * coeff 4 a) +
      (1 : ℚ) • (coeff 2 a * coeff 3 a) := by
  simp only [alt₂, coeff_smul, map_sub, coeff_scale, doubleWeight, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, zero_mul,
    mul_zero, zero_add, add_zero]
  algebra

theorem alt_6 (ha : coeff 0 a = 0) :
    coeff 6 (alt₂ a) =
      (-32 : ℚ) • (coeff 6 a) +
      (1 : ℚ) • (coeff 1 a * coeff 5 a) +
      (1 : ℚ) • (coeff 2 a * coeff 4 a) +
      (1/2 : ℚ) • (coeff 3 a^2) := by
  simp only [alt₂, coeff_smul, map_sub, coeff_scale, doubleWeight, convolution, sum_range_succ,
    sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.reduceAdd, ha, zero_mul,
    mul_zero, zero_add, add_zero]
  algebra

theorem twice_1 (ha : coeff 0 a = 0) :
    coeff 1 (alt₂ (alt₂ a)) =
      (1 : ℚ) • (coeff 1 a) := by
  rw [alt_1 (alt₂_zero ha)]
  simp only [alt_1 ha]
  algebra

theorem twice_2 (ha : coeff 0 a = 0) :
    coeff 2 (alt₂ (alt₂ a)) =
      (4 : ℚ) • (coeff 2 a) +
      (-1/2 : ℚ) • (coeff 1 a^2) := by
  rw [alt_2 (alt₂_zero ha)]
  simp only [alt_1 ha,alt_2 ha]
  algebra

theorem twice_3 (ha : coeff 0 a = 0) :
    coeff 3 (alt₂ (alt₂ a)) =
      (16 : ℚ) • (coeff 3 a) +
      (-2 : ℚ) • (coeff 1 a * coeff 2 a) +
      (-1/2 : ℚ) • (coeff 1 a^3) := by
  rw [alt_3 (alt₂_zero ha)]
  simp only [alt_1 ha,alt_2 ha,alt_3 ha]
  algebra

theorem twice_4 (ha : coeff 0 a = 0) :
    coeff 4 (alt₂ (alt₂ a)) =
      (64 : ℚ) • (coeff 4 a) +
      (-4 : ℚ) • (coeff 1 a * coeff 3 a) +
      (-2 : ℚ) • (coeff 2 a^2) +
      (-2 : ℚ) • (coeff 1 a^2 * coeff 2 a) +
      (1/8 : ℚ) • (coeff 1 a^4) := by
  rw [alt_4 (alt₂_zero ha)]
  simp only [alt_1 ha,alt_2 ha,alt_3 ha,alt_4 ha]
  algebra

theorem twice_5 (ha : coeff 0 a = 0) :
    coeff 5 (alt₂ (alt₂ a)) =
      (256 : ℚ) • (coeff 5 a) +
      (-8 : ℚ) • (coeff 1 a * coeff 4 a) +
      (-8 : ℚ) • (coeff 2 a * coeff 3 a) +
      (-3 : ℚ) • (coeff 1 a^2 * coeff 3 a) +
      (-5/2 : ℚ) • (coeff 1 a * coeff 2 a^2) +
      (1/2 : ℚ) • (coeff 1 a^3 * coeff 2 a) := by
  rw [alt_5 (alt₂_zero ha)]
  simp only [alt_1 ha,alt_2 ha,alt_3 ha,alt_4 ha,alt_5 ha]
  algebra

theorem twice_6 (ha : coeff 0 a = 0) :
    coeff 6 (alt₂ (alt₂ a)) =
      (1024 : ℚ) • (coeff 6 a) +
      (-16 : ℚ) • (coeff 1 a * coeff 5 a) +
      (-16 : ℚ) • (coeff 2 a * coeff 4 a) +
      (-8 : ℚ) • (coeff 3 a^2) +
      (-5 : ℚ) • (coeff 1 a^2 * coeff 4 a) +
      (-7 : ℚ) • (coeff 1 a * coeff 2 a * coeff 3 a) +
      (-1 : ℚ) • (coeff 2 a^3) +
      (1/2 : ℚ) • (coeff 1 a^3 * coeff 3 a) +
      (3/4 : ℚ) • (coeff 1 a^2 * coeff 2 a^2) := by
  rw [alt_6 (alt₂_zero ha)]
  simp only [alt_1 ha,alt_2 ha,alt_3 ha,alt_4 ha,alt_5 ha,alt_6 ha]
  algebra

#print axioms twice_6

end GradedComplete

end H4.HRR
end
