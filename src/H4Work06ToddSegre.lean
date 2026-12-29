import H4SeedProducts

/-!
# 階数六の射影束関係から商束作用を求める

低い六つの順像と射影束関係だけで整数係数の任意の高冪を計算する。
-/
noncomputable section
open AlgebraicGeometry H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {P X : Scheme.{0}} (U : Op P) (r : CH P 0 →+ CH X 0)
    (s : CH X 0 →+ CH P 0) (b : AddMonoid.End (CH X 0))

/-- 直線の規約で b は O(1) の第一 Chern 作用。 -/
def ProjectiveRelation : Prop :=
  (∀ j : ℕ, j < 5 → ∀ x, s ((b^j) (r x)) = 0) ∧
  (∀ x, s ((b^5) (r x)) = x) ∧
  ∀ x, ∑ j ∈ Finset.range 7, (b^(6-j)) (r (rankSix U j x)) = 0

private theorem quotient_sum (i : ℕ) (hi : 0 < i) (x : CH P 0) :
    ∑ j ∈ Finset.range (i+1), quotientChern U (i-j) (rankSix U j x) = 0 := by
  rw [← Finset.sum_range_reflect,Finset.sum_range_succ',add_comm]
  simp only [Nat.add_sub_cancel,Nat.sub_zero,Nat.sub_self,quotient_zero,AddMonoidHom.id_apply]
  refine Eq.trans ?_ (inverse_coeff U i hi x)
  apply congrArg (rankSix U i x + ·)
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [show i - (i - (j+1)) = j+1 by omega]

theorem segre (h : ProjectiveRelation U r s b) (i : ℕ) (x : CH P 0) :
    s ((b^(5+i)) (r x)) = quotientChern U i x := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    by_cases hi : i = 0
    · subst i
      rw [quotient_zero]
      exact h.2.1 x
    let z := fun j => s ((b^(5+i-j)) (r (rankSix U j x)))
    have zero : ∑ j ∈ Finset.range 7, z j = 0 := by
      have eq := congrArg (s.comp (b^(i-1))) (h.2.2 x)
      rw [map_zero,map_sum] at eq
      refine Eq.trans (Finset.sum_congr rfl ?_) eq
      intro j hj
      have := Finset.mem_range.mp hj
      dsimp only [z]
      rw [show 5+i-j = i-1+(6-j) by omega,pow_add]
      rfl
    have le (n : ℕ) (hn : i+1 ≤ n ∨ 7 ≤ n) (j : ℕ) (e : n ≤ j) : z j = 0 := by
      rcases hn with h' | h'
      · exact h.1 _ (by omega) _
      · dsimp [z,rankSix]
        rw [if_neg (show j ≠ 0 by omega),if_neg (show ¬j ≤ 6 by omega)]
        simp
    have trunc : ∑ j ∈ Finset.range (i+1), z j = 0 := by
      rw [← zero]
      rcases le_total (i+1) 7 with e|e
      · exact Finset.sum_subset (Finset.range_mono e) fun j _ hj =>
          le _ (.inl le_rfl) j (Nat.le_of_not_lt (mt Finset.mem_range.mpr hj))
      · exact (Finset.sum_subset (Finset.range_mono e) fun j _ hj =>
          le _ (.inr le_rfl) j (Nat.le_of_not_lt (mt Finset.mem_range.mpr hj))).symm
    have q := quotient_sum U i (by omega) x
    rw [Finset.sum_range_succ'] at trunc q
    have rest : ∑ j ∈ Finset.range i, z (j+1) =
        ∑ j ∈ Finset.range i, quotientChern U (i-(j+1)) (rankSix U (j+1) x) := by
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      dsimp only [z]
      rw [show 5+i-(j+1) = 5+(i-(j+1)) by omega,ih _ (by omega)]
    rw [rest] at trunc
    exact add_left_cancel (trunc.trans q.symm)

#print axioms segre
end H4.Work.T06
end
