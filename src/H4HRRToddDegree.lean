import H4HRRPieces

/-! # The logarithmic derivative determines all Todd polynomials -/
noncomputable section
namespace H4.HRR
open PowerSeries
set_option maxHeartbeats 400000
open Finset
universe u
namespace GradedComplete
variable {R : Type u} [CommRing R] [Algebra ℚ R]

theorem exponential_subst {f : R⟦X⟧} (h : constantCoeff f = 0) :
    exponential f = (exp R).subst f := by
  have hs := HasSubst.of_constantCoeff_zero' h
  ext n
  rw [exponential, coeff_mk, coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset (s := range (n+1))]
  · rw [map_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [coeff_smul, coeff_exp]
    simp [Algebra.smul_def]
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    by_contra hj'
    simp only [coe_range, Set.mem_Iio, not_lt] at hj'
    obtain ⟨g,hg⟩ := X_dvd_iff.mpr h
    apply hj
    rw [hg, mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

theorem constant_scale (a : R⟦X⟧) :
    constantCoeff (scale toddWeight a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_scale,toddWeights.1,zero_smul]

theorem td_zero (a : R⟦X⟧) : coeff 0 (td a) = 1 := by
  rw [td, exponential, coeff_mk, sum_range_one]
  simp

theorem td_deriv (a : R⟦X⟧) :
    d⁄dX R (td a) = td a * d⁄dX R (scale toddWeight a) := by
  rw [td, exponential_subst (constant_scale a),
    derivative_subst (HasSubst.of_constantCoeff_zero' (constant_scale a)), derivative_exp]

omit [Algebra ℚ R] in
theorem convolution (a b : R⟦X⟧) (n : ℕ) :
    coeff n (a*b) = ∑ j ∈ range (n+1), coeff j a * coeff (n-j) b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun i j ↦ coeff i a * coeff j b)]

theorem td_step (a : R⟦X⟧) (n : ℕ) :
    coeff (n+1) (td a) =
      (↑(n+1 : ℕ) : ℚ)⁻¹ • ∑ i ∈ range (n+1),
        coeff i (td a) * ((↑(n-i+1 : ℕ) * toddWeight (n-i+1) : ℚ) • coeff (n-i+1) a) := by
  have h := congrArg (coeff n) (td_deriv a)
  rw [coeff_derivative, convolution] at h
  have hn : (↑(n+1 : ℕ) : ℚ) ≠ 0 := by positivity
  apply (eq_inv_smul_iff₀ hn).mpr
  simp only [coeff_derivative, coeff_scale] at h
  simpa [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm] using h

theorem td_1 (f : R⟦X⟧) :
    coeff 1 (td f) =
      (1/2 : ℚ) • (coeff 1 f) := by
  obtain ⟨_,w1,w2,w3,w4,w5,w6⟩ := toddWeights
  rw [td_step f 0]
  norm_num [Finset.sum_range_succ,td_zero,w1]

theorem td_2 (f : R⟦X⟧) :
    coeff 2 (td f) =
      (-1/12 : ℚ) • (coeff 2 f) +
      (1/8 : ℚ) • (coeff 1 f^2) := by
  obtain ⟨_,w1,w2,w3,w4,w5,w6⟩ := toddWeights
  rw [td_step f 1]
  norm_num [Finset.sum_range_succ,td_zero,td_1,w1,w2]
  algebra

theorem td_3 (f : R⟦X⟧) :
    coeff 3 (td f) =
      (-1/24 : ℚ) • (coeff 1 f * coeff 2 f) +
      (1/48 : ℚ) • (coeff 1 f^3) := by
  obtain ⟨_,w1,w2,w3,w4,w5,w6⟩ := toddWeights
  rw [td_step f 2]
  norm_num [Finset.sum_range_succ,td_zero,td_1,td_2,w1,w2,w3]
  algebra
theorem td_4 (f : R⟦X⟧) :
    coeff 4 (td f) =
      (1/120 : ℚ) • (coeff 4 f) +
      (1/288 : ℚ) • (coeff 2 f^2) +
      (-1/96 : ℚ) • (coeff 1 f^2 * coeff 2 f) +
      (1/384 : ℚ) • (coeff 1 f^4) := by
  obtain ⟨_,w1,w2,w3,w4,w5,w6⟩ := toddWeights
  rw [td_step f 3]
  norm_num [Finset.sum_range_succ,td_zero,td_1,td_2,td_3,w1,w2,w3,w4]
  algebra

theorem td_5 (f : R⟦X⟧) :
    coeff 5 (td f) =
      (1/240 : ℚ) • (coeff 1 f * coeff 4 f) +
      (1/576 : ℚ) • (coeff 1 f * coeff 2 f^2) +
      (-1/576 : ℚ) • (coeff 1 f^3 * coeff 2 f) +
      (1/3840 : ℚ) • (coeff 1 f^5) := by
  obtain ⟨_,w1,w2,w3,w4,w5,w6⟩ := toddWeights
  rw [td_step f 4]
  norm_num [Finset.sum_range_succ,td_zero,td_1,td_2,td_3,td_4,w1,w2,w3,w4,w5]
  algebra

theorem td_6 (f : R⟦X⟧) :
    coeff 6 (td f) =
      (-1/252 : ℚ) • (coeff 6 f) +
      (-1/1440 : ℚ) • (coeff 2 f * coeff 4 f) +
      (1/960 : ℚ) • (coeff 1 f^2 * coeff 4 f) +
      (-1/10368 : ℚ) • (coeff 2 f^3) +
      (1/2304 : ℚ) • (coeff 1 f^2 * coeff 2 f^2) +
      (-1/4608 : ℚ) • (coeff 1 f^4 * coeff 2 f) +
      (1/46080 : ℚ) • (coeff 1 f^6) := by
  obtain ⟨_,w1,w2,w3,w4,w5,w6⟩ := toddWeights
  rw [td_step f 5]
  norm_num [Finset.sum_range_succ,td_zero,td_1,td_2,td_3,td_4,td_5,w1,w2,w3,w4,w5,w6]
  algebra

#print axioms td_6

end GradedComplete

end H4.HRR
end
