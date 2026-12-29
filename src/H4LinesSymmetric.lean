/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Ported from Lean 4.38.0-rc2 to 4.33.1, see ../Integration/LICENSE-Apache-2.0.
https://github.com/TauCetiProject/TauCeti/blob/b6b2d08d64b6f2d9b41875c56f4695859492ee98/TauCeti/RingTheory/MvPolynomial/Symmetric/Complete/Basic.lean
-/
import H4LinesExtract
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Finset.Sym
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
namespace TauCeti

theorem hsymm_eq_sum_piAntidiag {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*)
    [CommSemiring R] (d : ℕ) :
    MvPolynomial.hsymm σ R d =
      ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset σ) d,
        ∏ i, (MvPolynomial.X i : MvPolynomial σ R) ^ γ i := by
  rw [← Finset.map_sym_eq_piAntidiag, Finset.sum_map, Finset.sym_univ, MvPolynomial.hsymm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_multiset_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [Multiset.count_eq_zero_of_notMem (by simpa using hi), pow_zero]

theorem hsymm_option_succ (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]
    (n : ℕ) :
    MvPolynomial.hsymm (Option σ) R (n + 1) =
      MvPolynomial.X none * MvPolynomial.hsymm (Option σ) R n +
        MvPolynomial.rename some (MvPolynomial.hsymm σ R (n + 1)) := by
  rw [MvPolynomial.hsymm, ← symOptionSuccEquiv.symm.sum_comp, Fintype.sum_sum_type]
  simp [symOptionSuccEquiv, MvPolynomial.hsymm, Finset.mul_sum, map_multiset_prod,
    Sym.coe_cons]

theorem mk_hsymm_eq_prod_mk_pow {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*)
    [CommSemiring R] :
    PowerSeries.mk (fun n => MvPolynomial.hsymm σ R n) =
      ∏ i, PowerSeries.mk fun n => (MvPolynomial.X i : MvPolynomial σ R) ^ n := by
  ext d
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_prod, hsymm_eq_sum_piAntidiag, Finset.finsuppAntidiag,
    Finset.sum_map, ← Finset.sum_attach (Finset.piAntidiag Finset.univ d)]
  simp

end TauCeti

namespace H4.Stacks433.EulerGeometry.Lines.Vieta
open MvPolynomial

abbrev h (n : ℕ) := hsymm (Fin n) ℤ
def words (n : ℕ) (w : List ℕ) := (w.map (fun i => h n (i+1))).prod

theorem complete_h (k : ℕ) : completePoly k = h 6 k := by
  rw [completePoly, ← TauCeti.mk_hsymm_eq_prod_mk_pow, PowerSeries.coeff_mk]

theorem word_h (w : List ℕ) : wordPoly w = words 6 w := by
  simp only [wordPoly,words,complete_h]

theorem h_step (n k : ℕ) : h (n+1) (k+1) =
    X 0 * h (n+1) k + rename Fin.succ (h n (k+1)) := by
  have a := congrArg (rename (_root_.finSuccEquiv n).symm)
    (TauCeti.hsymm_option_succ (Fin n) ℤ k)
  rw [rename_hsymm,map_add,map_mul,rename_X,rename_hsymm,rename_rename] at a
  exact a

theorem h_empty (k : ℕ) : h 0 (k+1) = 0 := by
  rw [h, ← PowerSeries.coeff_mk (f := hsymm (Fin 0) ℤ),
    TauCeti.mk_hsymm_eq_prod_mk_pow]
  simp

#print axioms word_h
#print axioms h_step
#print axioms h_empty
end H4.Stacks433.EulerGeometry.Lines.Vieta
end
