import H4Work06ToddWhitney

/-! # 法直線の因子と六次までの仮想差を交換する -/
noncomputable section
open PowerSeries H4.LM.Todd H4.Work.T06
namespace H4.Stacks433.A5

section
variable {R : Type} [Ring R] (a b : ℕ → R) (x : R)

private theorem add_factor (s : PowerSeries R) (h : constantCoeff s = 1) (n : ℕ) :
    coeff n ((1 + C x * X) * s) = addLine (fun j => coeff j s) x n := by
  cases n with
  | zero => rw [addLine,coeff_zero_eq_constantCoeff_apply,map_mul,h,map_add,map_one,
      map_mul,constantCoeff_X,mul_zero,add_zero,one_mul]
  | succ n =>
    rw [addLine,add_mul,one_mul,mul_assoc,map_add,coeff_C_mul,coeff_succ_X_mul]

theorem virtual_line (ha : a 0 = 1) (n : ℕ) (hn : n ≤ 6) :
    virtual (addLine a x) b n = addLine (virtual a b) x n := by
  have ht (j : ℕ) (hj : j ≤ 6) : coeff j (totalSix a) = a j := by
    rw [totalSix,coeff_mk,if_pos hj]
    split
    · subst j; exact ha.symm
    · rfl
  have eq (j : ℕ) (hj : j ≤ 6) :
      coeff j (totalSix (addLine a x)) = coeff j ((1 + C x * X) * totalSix a) := by
    rw [add_factor x _ (total_constant a)]
    cases j with
    | zero => rw [coeff_zero_eq_constantCoeff_apply,total_constant,addLine]
    | succ j =>
      rw [totalSix,coeff_mk,if_neg (Nat.succ_ne_zero _),if_pos hj,addLine,addLine,ht _ hj,ht j (by omega)]
  have h : constantCoeff (virtualSeries a b) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact virtual_zero a b
  change coeff n (virtualSeries _ _) =
    addLine (fun j => coeff j (virtualSeries a b)) x n
  rw [← add_factor x _ h,virtualSeries,virtualSeries,← mul_assoc,coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have e : i + j = n := by simpa using hij
  rw [eq i (by omega)]

def cutSix (a : ℕ → R) (i : ℕ) := if 1 ≤ i ∧ i ≤ 6 then a i else 0

theorem cut_virtual : virtual (cutSix a) b = virtual a b := by
  have e : totalSix (cutSix a) = totalSix a := by
    ext i
    rw [totalSix,totalSix,coeff_mk,coeff_mk]
    by_cases hi : i = 0
    · rw [if_pos hi,if_pos hi]
    rw [if_neg hi,if_neg hi]
    by_cases h : i ≤ 6
    · rw [if_pos h,if_pos h,cutSix,if_pos ⟨by omega,h⟩]
    · rw [if_neg h,if_neg h]
  funext n
  rw [virtual,virtual,virtualSeries,virtualSeries,e]

end
#print axioms virtual_line
end H4.Stacks433.A5
end
