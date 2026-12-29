/-
Adapted from OpenAI math (Apache 2.0, ../Integration/LICENSE-Apache-2.0).
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/GroupTheory/PolycyclicRecognition/Algebra/VandermondeSubmoduleInterpolation.lean
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/Hadamard/Polynomials.lean
Lean 4.34.1 → 4.33.1. Use rational weights in place of complex row ratios.
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace OAI

/-! # Recover polynomial coefficients in a submodule from scalar evaluations -/

noncomputable section
namespace PolycyclicRecognition
open scoped Polynomial
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def scalarMatrixVec {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (v : Fin n → V) : Fin n → V :=
  fun i => ∑ j, A i j • v j

theorem scalarMatrixVec_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) (v : Fin n → V) :
    scalarMatrixVec (A * B) v = scalarMatrixVec A (scalarMatrixVec B v) := by
  funext i
  simp only [scalarMatrixVec, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]

@[simp] theorem scalarMatrixVec_one {n : ℕ} (v : Fin n → V) :
    scalarMatrixVec (1 : Matrix (Fin n) (Fin n) K) v = v := by
  classical
  funext i
  simp [scalarMatrixVec, Matrix.one_apply]

theorem mem_submodule_of_scalarMatrixVec_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A.det ≠ 0) (S : Submodule K V) (v : Fin n → V)
    (hv : ∀ i, scalarMatrixVec A v i ∈ S) (i : Fin n) : v i ∈ S := by
  have hi : scalarMatrixVec A⁻¹ (scalarMatrixVec A v) = v := by
    rw [← scalarMatrixVec_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
      scalarMatrixVec_one]
  rw [← hi]
  exact S.sum_mem (fun j _ => S.smul_mem _ (hv j))


end PolycyclicRecognition
end
end OAI

namespace H4.Stacks433.EulerGeometry.Lines.Vieta
open OAI.PolycyclicRecognition
noncomputable section
abbrev Index := Fin 6
noncomputable def elementary (v : Index → ℚ) (k : ℕ) : ℚ :=
  (Finset.univ.val.map v).esymm k

lemma elementary_eq_sum (v : Index → ℚ) (k : ℕ) :
    elementary v k = ∑ s ∈ Finset.univ.powersetCard k, ∏ i ∈ s, v i :=
  Finset.esymm_map_val v Finset.univ k

lemma elementary_zero (v : Index → ℚ) : elementary v 0 = 1 := by
  simp [elementary_eq_sum]

noncomputable def ratioPolynomial (v : Index → ℚ) : Polynomial ℚ :=
  ∏ i, (Polynomial.X - Polynomial.C (v i))

lemma ratioPolynomial_vieta (v : Index → ℚ) :
    ratioPolynomial v = ∑ k ∈ Finset.range 7,
      (-1) ^ k * (Polynomial.C (elementary v k) * Polynomial.X ^ (6 - k)) := by
  have h := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map v)
  simp only [Multiset.card_map, ← Finset.card_def,
    Finset.card_univ, Fintype.card_fin] at h
  simpa only [ratioPolynomial, Finset.prod_eq_multiset_prod, Multiset.map_map,
    Function.comp_apply, elementary] using h


def signed (v : Index → ℚ) (k : ℕ) : ℚ := (-1)^k * elementary v k

theorem at_root (v : Index → ℚ) (i : Index) :
    ∑ k ∈ Finset.range 7, v i ^ (6-k) * signed v k = 0 := by
  have e := congrArg (Polynomial.eval (v i)) (ratioPolynomial_vieta v)
  rw [ratioPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp), Polynomial.eval_finsetSum] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e.symm
  intro k _
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, signed]
  ring

/-- 六つの異なる有理数で測り、最高次が既知の六次式の係数を復元する。 -/
theorem recover (v : Index → ℚ) (hv : Function.Injective v) (c : ℕ → ℚ)
    (rel : ∀ i, ∑ k ∈ Finset.range 7, v i ^ (6-k) * c k = 0)
    (k : ℕ) (hk : k ≤ 6) : c k = signed v k * c 0 := by
  let b : Index → ℚ := fun j => c (6-j.val) - signed v (6-j.val) * c 0
  have hb (i : Index) : scalarMatrixVec (Matrix.vandermonde v) b i ∈ (⊥ : Submodule ℚ ℚ) := by
    rw [Submodule.mem_bot]
    have e := at_root v i
    have f := rel i
    simp only [scalarMatrixVec, Matrix.vandermonde_apply, smul_eq_mul, b, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      signed, elementary_zero] at e f ⊢
    norm_num at e f ⊢
    linear_combination f - c 0 * e
  by_cases h : k = 0
  · simp [h,signed,elementary_zero]
  let j : Fin 6 := ⟨6-k,by omega⟩
  have e := mem_submodule_of_scalarMatrixVec_mem _ (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
    _ b hb j
  rw [Submodule.mem_bot] at e
  simpa [b,j,Nat.sub_sub_self hk] using sub_eq_zero.mp e

#check recover
#print axioms recover
end
end H4.Stacks433.EulerGeometry.Lines.Vieta
