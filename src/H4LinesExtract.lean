import H4LinesIntegral
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # 六変数の整数多項式から、指定した順序の指数の係数を取り出す -/
noncomputable section
namespace H4.Stacks433.EulerGeometry.Lines.Vieta
open MvPolynomial
variable {n : ℕ}

def exponents : (n : ℕ) → List ℕ → (Fin n →₀ ℕ)
  | 0, _ => 0
  | n+1, a => (exponents n a.tail).cons (a.headD 0)

private theorem separate (p : MvPolynomial (Fin n) ℤ) :
    finSuccEquiv ℤ n (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,rename_X,finSuccEquiv_X_succ,map_mul]

theorem first_coeff (p : ℕ → MvPolynomial (Fin n) ℤ) (d : ℕ) (a : List ℕ)
    (ha : a.headD 0 ≤ d) :
    coeff (exponents (n+1) a)
      (∑ r ∈ Finset.range (d+1), rename Fin.succ (p r) * X 0 ^ r) =
    coeff (exponents n a.tail) (p (a.headD 0)) := by
  rw [exponents,← finSuccEquiv_coeff_coeff,map_sum,Polynomial.finsetSum_coeff]
  simp only [map_mul,map_pow,finSuccEquiv_X_zero,separate,Polynomial.coeff_C_mul_X_pow]
  simp only [Finset.sum_ite_eq, Finset.mem_range, if_pos (Nat.lt_succ_of_le ha)]

#print axioms first_coeff
end H4.Stacks433.EulerGeometry.Lines.Vieta
end
