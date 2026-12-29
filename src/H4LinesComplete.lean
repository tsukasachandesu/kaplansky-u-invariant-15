/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Adapted for H4 from Lean 4.38.0-rc2 to 4.33.1. See ../Integration/LICENSE-Apache-2.0.
https://github.com/TauCetiProject/TauCeti/blob/b6b2d08d64b6f2d9b41875c56f4695859492ee98/TauCeti/RingTheory/MvPolynomial/Symmetric/Elementary.lean
https://github.com/TauCetiProject/TauCeti/blob/b6b2d08d64b6f2d9b41875c56f4695859492ee98/TauCeti/RingTheory/MvPolynomial/Symmetric/Complete/Basic.lean
https://github.com/TauCetiProject/TauCeti/blob/b6b2d08d64b6f2d9b41875c56f4695859492ee98/TauCeti/RingTheory/MvPolynomial/Symmetric/Complete/Elementary.lean
Use the product of six geometric series after specialization to rational weights.
-/
import H4LinesVieta
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
theorem Multiset.esymm_cons {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]

namespace H4.Stacks433.EulerGeometry.Lines.Vieta
section
variable {R : Type*} [CommSemiring R]

theorem _root_.Multiset.mk_esymm_eq_prod_one_add_X (s : Multiset R) :
    PowerSeries.mk (fun n => s.esymm n) =
      (s.map fun a => 1 + PowerSeries.C a * PowerSeries.X).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    ext (_ | n)
    · simp [Multiset.esymm,Multiset.powersetCard_zero_left]
    · simp [Multiset.esymm,Multiset.powersetCard_zero_right]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih]
    ext (_ | n)
    · simp [Multiset.esymm,Multiset.powersetCard_zero_left]
    · simp [Multiset.esymm_cons, add_mul, mul_assoc, PowerSeries.coeff_succ_X_mul]

variable {σ : Type*} [Fintype σ]

theorem mk_multiset_esymm_eq_prod_one_add_X (w : σ → R) :
    PowerSeries.mk (fun n => (Finset.univ.val.map w).esymm n) =
      ∏ i, (1 + PowerSeries.C (w i) * PowerSeries.X) := by
  rw [Multiset.mk_esymm_eq_prod_one_add_X, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

theorem _root_.Multiset.esymm_map_mul {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (n : ℕ) :
    (s.map (a * ·)).esymm n = a ^ n * s.esymm n := by
  simpa only [smul_eq_mul] using (Multiset.pow_smul_esymm a n s).symm
end

open PowerSeries

def completeSeries (v : Index → ℚ) : PowerSeries ℚ :=
  ∏ i, PowerSeries.mk fun n => v i ^ n

def complete (v : Index → ℚ) (n : ℕ) := coeff n (completeSeries v)

theorem signed_series (v : Index → ℚ) :
    PowerSeries.mk (signed v) = ∏ i, (1 - C (v i) * X) := by
  have h := mk_multiset_esymm_eq_prod_one_add_X (fun i => (-1:ℚ) * v i)
  have e (n : ℕ) : signed v n =
      (Finset.univ.val.map (fun i => (-1:ℚ) * v i)).esymm n := by
    rw [signed,elementary,← Multiset.esymm_map_mul,Multiset.map_map]
    rfl
  rw [funext e,h]
  simp [sub_eq_add_neg]

private theorem geometric (a : ℚ) :
    (1 - C a * X) * PowerSeries.mk (fun n => a ^ n) = 1 := by
  ext (_ | n)
  · simp
  · simp [sub_mul,mul_assoc,coeff_succ_X_mul,pow_succ']

theorem inverse_complete (v : Index → ℚ) :
    PowerSeries.mk (signed v) * completeSeries v = 1 := by
  rw [signed_series,completeSeries,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => geometric _

theorem recurrence (v : Index → ℚ) (n : ℕ) :
    complete v (n+1) + ∑ i ∈ Finset.range (n+1), signed v (i+1) * complete v (n-i) = 0 := by
  have e := congrArg (coeff (n+1)) (inverse_complete v)
  rw [coeff_mul,coeff_one,if_neg (Nat.succ_ne_zero n),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ'] at e
  rw [add_comm]
  simpa only [coeff_mk,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,complete,
    show signed v 0 = 1 by simp [signed,elementary_zero],one_mul] using e

theorem complete_zero (v : Index → ℚ) : complete v 0 = 1 := by
  simp [complete,completeSeries,coeff_zero_eq_constantCoeff_apply]

#print axioms recurrence
#print axioms complete_zero
end H4.Stacks433.EulerGeometry.Lines.Vieta
end
