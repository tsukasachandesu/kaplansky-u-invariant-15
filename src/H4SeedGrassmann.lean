import H4SeedRestriction

/-!
# 通常の Grassmann 多様体では部分束の基底だけを選べばよい

6 列を選んだ空間は 15 × 6 行列空間の開部分になる。この開埋め込みと
各列を選ぶ局所化のデータから商束の Chern 単項式による生成を得る。
商束の 9 列を補う操作も、商束に対する Euler の式も使わない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.Generic.Cycles.Frame
open Product Low Diagonal
set_option backward.isDefEq.respectTransparency false

variable {G P X : Scheme.{0}} [IsIntegral G] {E : Op G} {U : Op P}

/-- 逆級数の係数を順に使い、部分束の作用を商束の語で書き直す。 -/
theorem subbundle_mem {d : ℕ} {x : CH G 0} (hx : x ∈ words (quotientChern E) d)
    (i : ℕ) : rankSix E i x ∈ words (quotientChern E) (d+i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · subst i; exact hx
    rw [eq_neg_of_add_eq_zero_left (inverse_coeff E i (by omega) x)]
    apply AddSubgroup.neg_mem
    apply AddSubgroup.sum_mem
    intro j hj
    have := Finset.mem_range.mp hj
    have v := Frame.mul_mem _ (j+1) (by omega) (ih (i-(j+1)) (by omega))
    rwa [show d+(i-(j+1))+(j+1) = d+i by omega] at v

/-- 通常の Gr での整数係数の生成。局所化の核は部分束の作用だけで処理する。 -/
theorem frame_generation {ρ : CH G 0 →+ CH X 0}
    (t : Tower (rankSix E) (rankSix E) ρ)
    (j : X ⟶ Spec (.of (MvPolynomial (Fin 90) ℚ))) [IsOpenImmersion j]
    (d : ℕ) : degree G 0 d ≤ words (quotientChern E) d := by
  have van := (positiveZero_affine ℚ 90).restrict j
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d; exact zero_degree _
    intro x hx
    refine t.kernel _ ?_ hx ?_
    · rintro i hi n rfl y hy
      have h := subbundle_mem (ih n (by omega) hy) i
      exact ⟨h,h⟩
    · have h := t.graded hx
      rw [van.degree_eq 0 (by omega : 0 < d)] at h
      exact h

omit [IsIntegral G] in
/-- 六つの部分束の作用が引き戻しと可換なら、商束の作用も全次数で可換。 -/
theorem quotient_natural (ρ : CH G 0 →+ CH P 0)
    (nat : ∀ i, 0 < i → i ≤ 6 → ∀ x, ρ (E i x) = U i (ρ x)) :
    ∀ i x, ρ (quotientChern E i x) = quotientChern U i (ρ x) := by
  have r (i : ℕ) (x : CH G 0) : ρ (rankSix E i x) = rankSix U i (ρ x) := by
    by_cases hi : i = 0
    · subst i; rfl
    by_cases h : i ≤ 6
    · simpa only [rankSix,if_neg hi,if_pos h] using nat i (by omega) h x
    · simp [rankSix,hi,h]
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro x
    cases i with
    | zero => rw [quotient_zero,quotient_zero]; rfl
    | succ i =>
      have a := inverse_coeff E (i+1) (by omega) x
      have b := inverse_coeff U (i+1) (by omega) (ρ x)
      rw [Finset.sum_range_succ,Nat.sub_self,rankSix_zero,← add_assoc] at a b
      rw [eq_neg_of_add_eq_zero_right a,eq_neg_of_add_eq_zero_right b,
        map_neg,map_add,map_sum,r]
      congr 2
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih (j+1) (by have := Finset.mem_range.mp hj; omega),r]

theorem quotient_compatible (ρ : CH G 0 →+ CH P 0)
    (nat : ∀ i, 0 < i → i ≤ 6 → ∀ x, ρ (E i x) = U i (ρ x)) :
    Compatible ρ (quotientChern E) (quotientChern U) :=
  fun _ x _ i _ _ => quotient_natural ρ nat i x

#print axioms frame_generation
#print axioms quotient_compatible
end H4.Generic.Cycles.Frame
end
