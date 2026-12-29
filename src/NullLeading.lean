import Weighted

/-!
# A constant null vector detecting the degree at infinity

Flip one nonzero component of the leading vector. This preserves its
quadratic value, while its pairing with the original leading vector
changes from zero to a nonzero scalar.
-/

namespace Kap15.Subform
open Polynomial
variable {F : Type} [Field F] [NeZero (2 : F)] {n : ℕ}
    {a : Fin n → F}

theorem flip_null (ha : ∀ i, a i ≠ 0) (w : Fin n → F)
    (hw : Q a w = 0) (j : Fin n) (hj : w j ≠ 0) :
    ∃ v : Fin n → F, Q a v = 0 ∧ v j ≠ 0 ∧ B a v w ≠ 0 := by
  let v := fun i => if i = j then -w i else w i
  have hv : Q a v = 0 := by
    rw [← hw]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v]
    split <;> simp
  have he : B a v w - Q a w = -(2*a j*w j^2) := by
    unfold B Q
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single j]
    · simp only [v,if_true]
      ring
    · intro i _ hi
      simp [v,hi,pow_two,mul_assoc]
    · simp
  rw [hw,sub_zero] at he
  exact ⟨v,hv,by simpa [v] using hj,he.symm ▸
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (NeZero.ne _) (ha j)) (pow_ne_zero _ hj))⟩

theorem null_leading (ha : ∀ i, a i ≠ 0) (y : Fin n → F[X])
    (hq : Q (fun i => C (a i)) y = 0)
    (d : ℕ) (hd : 0 < d) (hmax : ∀ i, (y i).natDegree ≤ d)
    (j : Fin n) (hj : (y j).natDegree = d) :
    ∃ v : Fin n → F, Q a v = 0 ∧ v j ≠ 0 ∧
      (B (fun i => C (a i)) (fun i => C (v i)) y).natDegree = d := by
  let w := fun i => (y i).coeff d
  have hc (i) : (C (a i) * y i ^ 2).coeff (2*d) = a i * w i ^ 2 := by
    rw [coeff_C_mul]
    rcases (hmax i).lt_or_eq with hlt | heq
    · have hsq : (y i ^ 2).natDegree < 2*d := natDegree_pow_le.trans_lt (by omega)
      have hw : w i = 0 := coeff_eq_zero_of_natDegree_lt hlt
      simp [coeff_eq_zero_of_natDegree_lt hsq,hw]
    · simp only [w,← heq,coeff_pow_mul_natDegree,coeff_natDegree]
  have hw : Q a w = 0 := by
    have h := congrArg (fun f : F[X] => f.coeff (2*d)) hq
    simpa only [Q,finsetSum_coeff,hc,coeff_zero] using h
  have hwj : w j ≠ 0 := by
    have h : y j ≠ 0 := by
      intro hz
      rw [hz,natDegree_zero] at hj
      omega
    unfold w
    rw [← hj,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h
  obtain ⟨v,hv,hjv,hn⟩ := flip_null ha w hw j hwj
  refine ⟨v,hv,hjv,?_⟩
  simp only [B,← map_mul]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (hmax i)
  · rw [finsetSum_coeff]
    simp only [coeff_C_mul]
    exact hn

end Kap15.Subform
