import H4SeedInverse

/-!
# 余次元 7 以上の初期生成

商束の一次類だけからなる語を Whitney の関係式で消去する。
この計算は整数係数の Chow 群で行い、乗法の交換は用いない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
namespace H4.Generic.Cycles.Frame
open Product
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {P X : Scheme.{0}} [IsIntegral P] {Q U : Op P}

/-- 少なくとも一つの添字が 2 以上となる語。 -/
inductive Higher (Q : Op P) : ℕ → CH P 0 → Prop
  | hit {d x} (i : ℕ) (hi : 2 ≤ i) : Word Q d x → Higher Q (d+i) (Q i x)
  | first {d x} : Higher Q d x → Higher Q (d+1) (Q 1 x)

def higher (Q : Op P) (d : ℕ) : AddSubgroup (CH P 0) :=
  AddSubgroup.closure {x | Higher Q d x}

theorem hit_mem (i : ℕ) (hi : 2 ≤ i) {d x} (hx : x ∈ words Q d) :
    Q i x ∈ higher Q (d+i) := by
  have h : words Q d ≤ (higher Q (d+i)).comap (Q i) :=
    (AddSubgroup.closure_le _).mpr fun _ e => AddSubgroup.subset_closure (Higher.hit i hi e)
  exact h hx

theorem first_mem {d x} (hx : x ∈ higher Q d) : Q 1 x ∈ higher Q (d+1) := by
  have h : higher Q d ≤ (higher Q (d+1)).comap (Q 1) :=
    (AddSubgroup.closure_le _).mpr fun _ e => AddSubgroup.subset_closure (Higher.first e)
  exact h hx

/-- 作用素の逆級数の式だけで一次類のみの積を除く。
    初期体の生成証明や基底を選ぶ空間には依存しない。 -/
theorem eliminate_first
    (coeff : ∀ i, 0 < i → ∀ x, U i x +
      ∑ j ∈ Finset.range i, Q (j+1) (U (i-(j+1)) x) = 0)
    (h₀ : ∀ x, U 0 x = x) (d : ℕ) :
    words Q d ≤ higher Q d ⊔ AddSubgroup.zmultiples (U d (prime 0 (genericPoint P))) := by
  let e := prime 0 (genericPoint P)
  let B := fun k => higher Q k ⊔ AddSubgroup.zmultiples (U k e)
  have expand (k : ℕ) : U k e ∈ words Q k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k = 0
      · subst k; rw [h₀]; exact AddSubgroup.subset_closure Word.unit
      rw [eq_neg_of_add_eq_zero_left (coeff k (by omega) e)]
      apply AddSubgroup.neg_mem
      apply AddSubgroup.sum_mem
      intro j hj
      have := Finset.mem_range.mp hj
      have m := Frame.mul_mem Q (j+1) (by omega) (ih (k-(j+1)) (by omega))
      rwa [Nat.sub_add_cancel (by omega : j+1 ≤ k)] at m
  have mem (k : ℕ) : U k e ∈ B k :=
    (show AddSubgroup.zmultiples (U k e) ≤ B k from le_sup_right)
      (AddSubgroup.mem_zmultiples _)
  have move (k : ℕ) : B k ≤ (B (k+1)).comap (Q 1) := by
    have inc : higher Q (k+1) ≤ B (k+1) := le_sup_left
    refine sup_le (fun _ hx => inc (first_mem hx)) (AddSubgroup.zmultiples_le.mpr ?_)
    change Q 1 (U k e) ∈ B (k+1)
    have rel := coeff (k+1) (by omega) e
    rw [Finset.sum_range_succ',Nat.add_sub_cancel,← add_assoc] at rel
    rw [eq_neg_of_add_eq_zero_right rel]
    apply (B (k+1)).neg_mem
    refine (B (k+1)).add_mem (mem _) ((B (k+1)).sum_mem ?_)
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have m := hit_mem (Q:=Q) (j+1+1) (by omega) (expand (k+1-(j+1+1)))
    rw [Nat.sub_add_cancel (by omega : j+1+1 ≤ k+1)] at m
    exact inc m
  refine (AddSubgroup.closure_le _).mpr ?_
  intro x hx
  change Word Q d x at hx
  change x ∈ B d
  induction hx with
  | unit => have h := mem 0; rw [h₀] at h; exact h
  | @mul k z i hi hw ih =>
    by_cases t : i = 1
    · subst i; exact move k ih
    · exact (show higher Q (k+i) ≤ B (k+i) from le_sup_left)
        (AddSubgroup.subset_closure (Higher.hit i (by omega) hw))

end H4.Generic.Cycles.Frame

namespace H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.LM.Corrected
variable {P X : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of K₀)} {D : Planes p}
    {s : Stage X P} {ρ : CH P 0 →+ CH X 0} {U : Op P}

theorem high_words (U : Op P) (d : ℕ) (hd : 6 < d) :
    words (quotientChern U) d ≤ higher (quotientChern U) d := by
  have h := eliminate_first (U:=rankSix U) (Q:=quotientChern U)
    (inverse_coeff U) (rankSix_zero U) d
  simpa [rankSix,show d ≠ 0 by omega,hd.not_ge] using h

theorem Chain.high_generation (a : Chain D (rankSix U) (quotientChern U) 15 s ρ)
    (d : ℕ) (hd : 6 < d) : degree P 0 d ≤ higher (quotientChern U) d :=
  (a.quotient_generation d).trans (high_words U d hd)

theorem Chain.high_eight [LocallyOfFiniteType p]
    (a : Chain D (rankSix U) (quotientChern U) 15 s ρ) :
    chow P 8 ≤ (higher (quotientChern U) 8).map (reduce 8) := by
  refine (Low.chow_eq p 8).le.trans ?_
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨Product.cl 0 z,a.high_generation 8 (by decide) ⟨z,hz,rfl⟩,rfl⟩

#print axioms Chain.high_generation
#print axioms Chain.high_eight
end H4.Generic.Cycles.Diagonal
end
