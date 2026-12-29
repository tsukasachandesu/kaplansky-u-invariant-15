import Translate

/-!
# Realizing weighted total degree by translation

Over an infinite field a suitable polynomial translation realizes any
nonnegative weighting. Specializing the auxiliary variables to zero
detects its leading coefficient as a value of the top weighted part.
-/

namespace Kap15.Translate
open Polynomial
variable {F σ : Type} [Field F] (w : σ → ℕ) (c : σ → F)

noncomputable def ray (i : σ) : F[X] := C (c i) * X ^ w i

theorem path_degree_le (p : MvPolynomial σ F) :
    (path (ray w c) p).natDegree ≤ p.weightedTotalDegree w := by
  change (MvPolynomial.eval₂ (C.comp MvPolynomial.C)
    (fun i => C (MvPolynomial.X i) + (ray w c i).map MvPolynomial.C) p).natDegree ≤ _
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  refine (natDegree_mul_le).trans ?_
  rw [RingHom.comp_apply, natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans (le_trans ?_ (MvPolynomial.le_weightedTotalDegree w hd))
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul]
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left _ ?_)
  apply (natDegree_add_le _ _).trans
  rw [natDegree_C, max_eq_right (Nat.zero_le _)]
  refine natDegree_map_le.trans ?_
  unfold ray
  exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add, natDegree_X_pow])

theorem specialize_monomial (d : σ →₀ ℕ) (a : F) :
    (path (ray w c) (MvPolynomial.monomial d a)).map (MvPolynomial.eval (fun _ => (0 : F))) =
      C (a * d.prod (fun i e => c i ^ e)) * X ^ Finsupp.weight w d := by
  rw [MvPolynomial.monomial_eq, map_mul, path_C, Finsupp.prod, map_prod]
  simp only [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.eval_C,
    Polynomial.map_prod, map_pow, path_X, Polynomial.map_pow, Polynomial.map_add,
    MvPolynomial.eval_X, map_zero, zero_add, ray, Polynomial.map_X]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum,
    smul_eq_mul, Finsupp.prod, map_mul, map_prod, map_pow]
  simp only [mul_assoc, Nat.mul_comm]

theorem specialize_coeff (p : MvPolynomial σ F) (n : ℕ) :
    ((path (ray w c) p).map (MvPolynomial.eval (fun _ => (0 : F)))).coeff n =
      MvPolynomial.eval c (MvPolynomial.weightedHomogeneousComponent w n p) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Polynomial.map_sum, finsetSum_coeff,
    MvPolynomial.weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  rw [specialize_monomial, coeff_C_mul_X_pow, MvPolynomial.eval_monomial]
  by_cases he : n = Finsupp.weight w d
  · rw [if_pos he, if_pos he.symm]
  · rw [if_neg he, if_neg (Ne.symm he)]

theorem realize [Infinite F] {p : MvPolynomial σ F} (hp : p ≠ 0) :
    ∃ h : σ → F[X], (path h p).natDegree = p.weightedTotalDegree w := by
  classical
  let n := p.weightedTotalDegree w
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup p.support
    (MvPolynomial.support_nonempty.mpr hp) (Finsupp.weight w)
  have e : Finsupp.weight w d = n := he.symm
  have hz : MvPolynomial.weightedHomogeneousComponent w n p ≠ 0 := by
    intro z
    have h := congrArg (MvPolynomial.coeff d) z
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos e,
      MvPolynomial.coeff_zero] at h
    exact (MvPolynomial.mem_support_iff.mp hd) h
  have ex : ∃ b : σ → F,
      MvPolynomial.eval b (MvPolynomial.weightedHomogeneousComponent w n p) ≠ 0 := by
    by_contra! bad
    exact hz (MvPolynomial.funext fun b => (bad b).trans (map_zero _).symm)
  obtain ⟨b, hb⟩ := ex
  refine ⟨ray w b, le_antisymm (path_degree_le w b p) ?_⟩
  rw [← specialize_coeff] at hb
  exact (le_natDegree_of_ne_zero hb).trans natDegree_map_le

theorem weight_total (p : MvPolynomial σ F) :
    p.weightedTotalDegree (fun _ => 1 : σ → ℕ) = p.totalDegree := by
  rw [MvPolynomial.totalDegree_eq, MvPolynomial.weightedTotalDegree]
  apply Finset.sup_congr rfl
  intro d _
  rw [Finsupp.weight_apply, Finsupp.card_toMultiset]
  simp [smul_eq_mul]
  rfl

theorem weight_single [DecidableEq σ] (i : σ) (p : MvPolynomial σ F) :
    p.weightedTotalDegree (fun j => if j = i then 1 else 0 : σ → ℕ) = p.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.weightedTotalDegree]
  apply Finset.sup_congr rfl
  intro d _
  rw [Finsupp.weight_apply, Finsupp.sum]
  by_cases hi : i ∈ d.support
  · simp [smul_eq_mul, hi]
  · simp [smul_eq_mul, hi, Finsupp.notMem_support_iff.mp hi]

end Kap15.Translate
