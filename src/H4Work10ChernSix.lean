import H4SeedGrassmann
import H4Work06ToddSegre

/-! # 射影束の六次関係を引き戻して Chern 作用を比較する
移送先の低い六つの順像が、二つのモニックな関係の差の係数を検出する。
移送元の順像や、体拡大と固有順像の交換は不要。 -/
noncomputable section
open AlgebraicGeometry H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T10
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {P X T Y : Scheme.{0}}
    {r : CH T 0 →+ CH Y 0} {s : CH Y 0 →+ CH T 0}
    {b : AddMonoid.End (CH Y 0)} {V : Op T}

/-- 先頭の差は 0。残りは b^(i-1) を掛けて順像すると i 番目の差だけ残る。 -/
theorem detect_six (h : T06.ProjectiveRelation V r s b) (v : ℕ → CH T 0)
    (h0 : v 0 = 0) (van : ∑ j ∈ Finset.range 7, (b^(6-j)) (r (v j)) = 0)
    (i : ℕ) (hi : i ≤ 6) : v i = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · subst i; exact h0
    have e := congrArg (s.comp (b^(i-1))) van
    rw [map_zero,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))] at e
    · have pow : ∀ n, (s.comp (b^(i-1))) ((b^(6-n)) (r (v n))) =
          s ((b^(i-1+(6-n))) (r (v n))) := by intro n; rw [pow_add]; rfl
      rw [pow,show i-1+(6-i) = 5 by omega,h.2.1] at e
      exact e
    · intro j hj hji
      have hj' := Finset.mem_range.mp hj
      rcases lt_or_gt_of_ne hji with lt|gt
      · rw [ih j lt (by omega),map_zero,map_zero,map_zero]
      · have drop := h.1 (i-1+(6-j)) (by omega) (v j)
        rw [pow_add] at drop
        exact drop

variable {l : CH P 0 →+ CH X 0} {a : AddMonoid.End (CH X 0)}
    {U : Op P} (ρ : CH P 0 →+ CH T 0) (σ : CH X 0 →+ CH Y 0)

/-- 六次式の自然性から商束の全ての係数が移る。 -/
theorem chern_of_six
    (src : ∀ x, ∑ j ∈ Finset.range 7, (a^(6-j)) (l (rankSix U j x)) = 0)
    (tgt : T06.ProjectiveRelation V r s b)
    (base : ∀ x, σ (l x) = r (ρ x))
    (line : ∀ z, σ (a z) = b (σ z)) :
    ∀ i x, ρ (quotientChern U i x) = quotientChern V i (ρ x) := by
  apply quotient_natural
  intro i hi hi' x
  have hp (k : ℕ) (z : CH X 0) : σ ((a^k) z) = (b^k) (σ z) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ']
      exact (line _).trans (congrArg b ih)
  let v := fun j => ρ (rankSix U j x) - rankSix V j (ρ x)
  have h0 : v 0 = 0 := sub_self _
  have van : ∑ j ∈ Finset.range 7, (b^(6-j)) (r (v j)) = 0 := by
    have e := congrArg σ (src x)
    rw [map_zero,map_sum] at e
    simp only [hp,base] at e
    simp only [v,map_sub,Finset.sum_sub_distrib,e,tgt.2.2,sub_self]
  have eq := sub_eq_zero.mp (detect_six tgt v h0 van i hi')
  simpa only [rankSix,if_neg hi.ne',if_pos hi'] using eq

#print axioms chern_of_six
end H4.Work.T10
end
