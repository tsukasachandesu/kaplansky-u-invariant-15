import SectionLead

/-!
# Bounding powers of a space spanned by a prescribed number of elements
-/

namespace Kap15.Hilbert
open Module Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F L : Type} [Field F] [Field L] [Algebra F L]
    {U V : Submodule F L} {j k : ℕ}

theorem dim_single_mul_le (x : L) (U : Submodule F L) :
    dim ((F ∙ x) * U) ≤ dim U := by
  by_cases h : x = 0
  · subst x
    rw [span_singleton_eq_bot.mpr rfl,Submodule.bot_mul,dim,finrank_bot]
    exact Int.natCast_nonneg _
  exact le_of_eq (dim_mul h U)

theorem dim_sup_le (hu : U.FG) (hv : V.FG) : dim (U ⊔ V) ≤ dim U + dim V := by
  have h := dim_sup _ _ hu hv
  have hp : 0 ≤ dim (U ⊓ V) := Int.natCast_nonneg _
  omega

theorem dim_span_step (u : Fin (j+2) → L) (hu : U.FG) (n : ℕ) :
    dim ((span F (Set.range u))^(n+1) * U) ≤
      dim ((span F (Set.range (Fin.tail u)))^(n+1) * U) +
      dim ((span F (Set.range u))^n * U) := by
  let R := F ∙ u 0
  let V := span F (Set.range (Fin.tail u))
  have hr : R.FG := fg_span_singleton _
  have hv : V.FG := fg_span (Set.finite_range _)
  rw [Fin.range_fin_succ u,span_insert,sup_pow,Submodule.sup_mul,mul_assoc]
  exact (dim_sup_le ((hv.pow _).mul hu) (hr.mul (((hr.sup hv).pow _).mul hu))).trans
    (add_le_add le_rfl (dim_single_mul_le _ _))

theorem dim_span_pow_succ (u : Fin (j+1) → L) (hu : U.FG) (n : ℕ) :
    dim ((span F (Set.range u))^n * U) ≤ ((n:ℤ)+1)^j * dim U := by
  induction j generalizing n with
  | zero =>
    have he : Set.range u = {u 0} := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact congrArg u (show i = 0 by omega)
      · intro h
        exact ⟨0,(Set.mem_singleton_iff.mp h).symm⟩
    rw [he,span_pow,Set.singleton_pow,pow_zero,one_mul]
    exact dim_single_mul_le _ _
  | succ j ih =>
    induction n with
    | zero => simp
    | succ n hn =>
      refine (dim_span_step u hu n).trans ((add_le_add (ih _ (n+1)) hn).trans ?_)
      have h₀ : 0 ≤ dim U := Int.natCast_nonneg _
      have he : ((n:ℤ)+1)^j ≤ ((↑(n+1):ℤ)+1)^j := by
        gcongr
        omega
      rw [pow_succ,pow_succ]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (by positivity : (0:ℤ) ≤ n+1)) h₀)).trans_eq ?_
      push_cast
      ring

theorem dim_span_pow {u : Fin j → L} (hj : j ≤ k+1) (hu : U.FG) (n : ℕ) :
    dim ((span F (Set.range u))^n * U) ≤ ((n:ℤ)+1)^k * dim U := by
  have h₀ : 0 ≤ dim U := Int.natCast_nonneg _
  cases j with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      have he : Set.range u = ∅ := Set.range_eq_empty _
      rw [he,span_empty,pow_succ,Submodule.mul_bot,Submodule.bot_mul,dim,finrank_bot]
      exact mul_nonneg (by positivity) h₀
  | succ j =>
    apply (dim_span_pow_succ u hu n).trans
    apply mul_le_mul_of_nonneg_right _ h₀
    exact pow_le_pow_right₀ (by omega) (Nat.le_of_succ_le_succ hj)

end Kap15.Hilbert
