import H4SeedFrames

/-!
# 普遍完全列と斉次生成

基底を選んだ後で消える類について、Whitney の公式により U の作用を
Q の作用に直す。各次数の加法的生成を示すだけなので Chow 環の積の
構成も、作用素の可換性も必要ない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.Generic.Cycles.Frame
open Product Low
variable {P X : Scheme.{0}} [IsIntegral P] {U Q : Op P}
  {ρ : CH P 0 →+ CH X 0}

/-- C(Q)C(U) = 1 の正次数部分。Q₀ = id の項だけを外に出す。 -/
structure Whitney (U Q : Op P) : Prop where
  graded : ∀ i n x, x ∈ degree P 0 n → U i x ∈ degree P 0 (n+i)
  coeff : ∀ i, 0 < i → ∀ x, U i x +
    ∑ j ∈ Finset.range i, Q (j+1) (U (i-(j+1)) x) = 0

/-- 商束の Chern 作用素を順に基本類に作用させたもの。 -/
inductive Word (Q : Op P) : ℕ → CH P 0 → Prop
  | unit : Word Q 0 (prime 0 (genericPoint P))
  | mul {d : ℕ} {x : CH P 0} (i : ℕ) (hi : 0 < i) :
      Word Q d x → Word Q (d+i) (Q i x)

def words (Q : Op P) (d : ℕ) : AddSubgroup (CH P 0) :=
  AddSubgroup.closure {x | Word Q d x}

theorem mul_mem (Q : Op P) (i : ℕ) (hi : 0 < i) {n : ℕ} {x : CH P 0}
    (hx : x ∈ words Q n) : Q i x ∈ words Q (n+i) := by
  have h : words Q n ≤ (words Q (n+i)).comap (Q i) :=
    (AddSubgroup.closure_le _).mpr fun _ e =>
      AddSubgroup.subset_closure (Word.mul i hi e)
  exact h hx

/-- 余次元零は整スキームの基本類で生成される。 -/
theorem zero_degree (Q : Op P) : degree P 0 0 ≤ words Q 0 := by
  rintro _ ⟨z,hz,rfl⟩
  apply of_primes
  intro t ht
  have h : t = genericPoint P := by
    by_contra e
    have ne := Order.coheight_pos_of_lt_top (strict_generic e)
    rw [hz t ht,Nat.cast_zero] at ne
    exact lt_irrefl _ ne
  rw [h]
  exact AddSubgroup.subset_closure Word.unit

/-- 正次数の Chow 群が消える空間まで基底を選ぶと、各次数で
    商束の Chern 単項式が整数係数の Chow 群を生成する。 -/
theorem Tower.generated (t : Tower U Q ρ) (w : Whitney U Q)
    (h : PositiveZero X) (d : ℕ) : degree P 0 d ≤ words Q d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d; exact zero_degree Q
    intro x hx
    refine t.kernel (words Q d) ?_ hx ?_
    · intro i hi n nd v hv
      have step (j : ℕ) (hj : 0 < j) (k : ℕ) (e : k+j = d)
          (a : CH P 0) (ha : a ∈ degree P 0 k) : Q j a ∈ words Q d := by
        rw [← e]
        exact mul_mem Q j hj (ih k (by omega) ha)
      refine ⟨?_,step i hi n nd v hv⟩
      rw [eq_neg_of_add_eq_zero_left (w.coeff i hi v)]
      apply (words Q d).neg_mem
      apply (words Q d).sum_mem
      intro j hj
      have := Finset.mem_range.mp hj
      exact step (j+1) (by omega) (n+(i-(j+1))) (by omega) _ (w.graded _ _ v hv)
    · have hm := t.graded hx
      rw [h.degree_eq 0 (Nat.pos_of_ne_zero hd)] at hm
      exact hm

open H4.LM.Corrected

/-- H4 で用いる法 8 の部分群へ係数を還元する。 -/
theorem Tower.chow_span {k : Type} [Field k] (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (t : Tower U Q ρ) (w : Whitney U Q) (h : PositiveZero X) (d : ℕ) :
    chow P d ≤ (words Q d).map (reduce 8) := by
  rw [chow_eq p d]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨cl 0 z,t.generated w h d ⟨z,hz,rfl⟩,rfl⟩

#print axioms Tower.chow_span
end H4.Generic.Cycles.Frame
end
