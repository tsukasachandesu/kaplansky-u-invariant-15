import H4TwoGeneration

/-! # 余次元 5 の商束の積を 5 の七つの分割にまとめる -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame
namespace H4.Stacks433.B.TwoGeneration
set_option maxHeartbeats 520000

variable {X : Scheme.{0}} [IsIntegral X]

/-- 重み 5 以下の語の中で逆転している、隣り合った作用の交換だけを使う。 -/
def FiveCommute (c : Op X) : Prop :=
  ∀ {d x}, Word c d x → ∀ i j, 0 < i → i < j → d + j + i ≤ 5 →
    c i (c j x) = c j (c i x)

/-- 第一添字は総重み、第二添字は最後に作用した最大の次数。 -/
private inductive SortedWord (c : Op X) : ℕ → ℕ → CH X 0 → Prop
  | unit : SortedWord c 0 0 (prime 0 (genericPoint X))
  | mul {d i x} (j : ℕ) (hj : 0 < j) (hij : i ≤ j) :
      SortedWord c d i x → SortedWord c (d+j) j (c j x)

variable {c : Op X} {d i : ℕ} {x : CH X 0}

private theorem toWord (h : SortedWord c d i x) : Word c d x := by
  induction h with
  | unit => exact Word.unit
  | mul j hj _ _ ih => exact Word.mul j hj ih

private theorem insertWord (hc : FiveCommute c) (h : SortedWord c d i x)
    (k : ℕ) (hk : 0 < k) (limit : d+k ≤ 5) :
    SortedWord c (d+k) (max i k) (c k x) := by
  induction h with
  | unit =>
    rw [max_eq_right (Nat.zero_le k)]
    exact SortedWord.mul k hk (Nat.zero_le _) SortedWord.unit
  | @mul d i x j hj hij h ih =>
    by_cases he : j ≤ k
    · rw [max_eq_right he]
      exact SortedWord.mul k hk he (SortedWord.mul j hj hij h)
    · have hkj : k < j := lt_of_not_ge he
      rw [hc (toWord h) k j hk hkj limit, max_eq_left hkj.le, show d+j+k = d+k+j by omega]
      exact SortedWord.mul j hj (max_le hij hkj.le) (ih (by omega))

private theorem sortWord (hc : FiveCommute c) (h : Word c d x) (limit : d ≤ 5) :
    ∃ i, SortedWord c d i x := by
  induction h with
  | unit => exact ⟨0,SortedWord.unit⟩
  | mul j hj _ ih =>
    obtain ⟨i,hi⟩ := ih (by omega)
    exact ⟨_,insertWord hc hi j hj limit⟩

local notation "u₀" => prime 0 (genericPoint Gr.fiber)

theorem five_partitions (hc : FiveCommute Q) (P : CH Gr.fiber 0 → Prop)
    (h5 : P (Q 5 u₀))
    (h14 : P (Q 4 (Q 1 u₀)))
    (h23 : P (Q 3 (Q 2 u₀)))
    (h113 : P (Q 3 (Q 1 (Q 1 u₀))))
    (h122 : P (Q 2 (Q 2 (Q 1 u₀))))
    (h1112 : P (Q 2 (Q 1 (Q 1 (Q 1 u₀)))))
    (h11111 : P (Q 1 (Q 1 (Q 1 (Q 1 (Q 1 u₀)))))) :
    ∀ x, Word Q 5 x → P x := by
  intro x hx
  obtain ⟨a,hi⟩ := sortWord hc hx (by decide)
  generalize hd : (5 : ℕ) = n at hi
  cases hi with
  | unit => omega
  | @mul _ b _ _ _ _ h =>
    cases h with
    | unit => rw [show a = 5 by omega]; exact h5
    | @mul _ c _ _ _ _ h =>
      cases h with
      | unit =>
        rcases (show b = 1 ∨ b = 2 by omega) with rfl|rfl
        · rw [show a = 4 by omega]; exact h14
        · rw [show a = 3 by omega]; exact h23
      | @mul _ e _ _ _ _ h =>
        cases h with
        | unit =>
          rcases (show b = 1 ∨ b = 2 by omega) with rfl|rfl
          · rw [show a = 3 by omega, show c = 1 by omega]; exact h113
          · rw [show a = 2 by omega, show c = 1 by omega]; exact h122
        | @mul _ f _ _ _ _ h =>
          cases h with
          | unit =>
            rw [show a = 2 by omega, show b = 1 by omega, show c = 1 by omega,
              show e = 1 by omega]
            exact h1112
          | @mul _ _ _ _ _ _ h =>
            cases h with
            | unit =>
              rw [show a = 1 by omega, show b = 1 by omega, show c = 1 by omega,
                show e = 1 by omega, show f = 1 by omega]
              exact h11111
            | mul => omega

#print axioms five_partitions
end H4.Stacks433.B.TwoGeneration
end
