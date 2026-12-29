import H4HRRGradedExp

/-! # The actual logarithmic weights in the Todd operation, through degree six -/
noncomputable section
namespace H4.HRR
open PowerSeries
set_option maxHeartbeats 400000

theorem derivative_logTodd :
    d⁄dX ℚ logTodd * toddSeries = d⁄dX ℚ toddSeries := by
  rw [logTodd, logOf_eq, derivative_subst hasSubst_toddSeries_sub_one, map_sub,
    Derivation.map_one_eq_zero, sub_zero, mul_right_comm]
  have h := congrArg (substAlgHom hasSubst_toddSeries_sub_one)
    derivative_log_mul_one_add_X
  rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hasSubst_toddSeries_sub_one,
    add_sub_cancel] at h
  rw [h, one_mul]

theorem logTodd_rec :
    X * d⁄dX ℚ logTodd = 1 + X - toddSeries := by
  apply mul_right_cancel₀ (show toddSeries ≠ 0 from fun e ↦
    one_ne_zero (α := ℚ) (by rw [← constantCoeff_toddSeries, e, map_zero]))
  rw [mul_assoc, derivative_logTodd, X_mul_derivative_toddSeries]
  linear_combination toddSeries * toddSeries_mul_one_sub_expNeg

theorem logTodd_coeff (n : ℕ) :
    (↑(n+1 : ℕ) : ℚ) * coeff (n+1) logTodd =
      (if n = 0 then 1 else 0) - coeff (n+1) toddSeries := by
  have h := congrArg (coeff (n+1)) logTodd_rec
  rw [mul_comm X, coeff_succ_mul_X, coeff_derivative, map_sub, map_add, coeff_one,
    if_neg (Nat.succ_ne_zero _), zero_add, coeff_X] at h
  simpa [mul_comm] using h

open GradedComplete

theorem toddWeight_succ (n : ℕ) :
    toddWeight (n+1) = if n = 0 then 1/2 else -bernoulli' (n+1) / (n+1 : ℚ) := by
  have h := logTodd_coeff n
  rw [toddSeries, bernoulli'PowerSeries, coeff_mk, Algebra.algebraMap_self_apply] at h
  unfold toddWeight
  cases n with
  | zero => norm_num at h ⊢; exact h
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero _)] at h ⊢
    rw [zero_sub] at h
    have hn : (((n+1+1 : ℕ).factorial) : ℚ) ≠ 0 := by positivity
    push_cast at h ⊢
    field_simp at h ⊢
    linear_combination h

private theorem b5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2,rfl⟩ (by decide)
private theorem b6 : bernoulli' 6 = 1/42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, b5]

theorem toddWeights :
    toddWeight 0 = 0 ∧ toddWeight 1 = 1/2 ∧ toddWeight 2 = -1/12 ∧
    toddWeight 3 = 0 ∧ toddWeight 4 = 1/120 ∧ toddWeight 5 = 0 ∧
    toddWeight 6 = -1/252 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [toddWeight, coeff_zero_eq_constantCoeff_apply, constantCoeff_logTodd, mul_zero]
  all_goals rw [toddWeight_succ]; norm_num [b5, b6]

#print axioms toddWeights

end H4.HRR
end
