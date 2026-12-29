import H4TwoOperators

/-! # 可換環での法 2 の実現から商束の階数恒等式と余次元 5 の七つの試験へ -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Stacks433.B.TwoGeneration
open H4.Work.T09 H4.Work.T09.GrNumbers
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {A : Type*} [CommRing A] {U : ℕ → AddMonoid.End G}

/-- 二つの重みでの通常の積だけを実現する。作用素そのものの可換性は不要。 -/
def Realizes (q : ℕ → A) (v : A →+ CH Gr.fiber 2) : Prop :=
  ∀ l : List ℕ, (l.sum = 5 ∨ l.sum = 8) → (∀ i ∈ l, 0 < i) →
    reduce 2 (fiberWord l) = v (l.map q).prod

theorem apply_outer {P : Scheme.{0}} (c : Op P) (l : List ℕ)
    (p : ∀ i ∈ l, 0 < i) (x : CH P 0) :
    Direct.applyList c (indices l) x = outer c x l.reverse := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have hi := p i (by simp)
    rw [List.reverse_cons,outer,List.foldr_append]
    change Direct.applyList c (indices l) (c (i-1+1) x) = outer c (c i x) l.reverse
    rw [show i-1+1 = i by omega]
    exact ih (fun j hj => p j (List.mem_cons_of_mem _ hj)) _

theorem word_composition {P : Scheme.{0}} [IsIntegral P] {c : Op P}
    {n : ℕ} {x : CH P 0} (w : Word c n x) :
    ∃ l ∈ compositions n, x = outer c (prime 0 (genericPoint P)) l := by
  induction w with
  | unit => exact ⟨[],by simp [compositions],rfl⟩
  | @mul d x i hi _ ih =>
    obtain ⟨l,hl,rfl⟩ := ih
    refine ⟨i :: l,?_,rfl⟩
    cases i with
    | zero => omega
    | succ j =>
      rw [show d+(j+1) = d+j+1 by omega,compositions,List.mem_flatMap]
      refine ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,?_,rfl⟩⟩
      rwa [Nat.add_sub_cancel]

local notation "e₀" => prime 0 (genericPoint Gr.fiber)

variable (q : ℕ → A) (v : A →+ CH Gr.fiber 2) (h : Realizes q v)
include h

private theorem realize_outer (l : List ℕ) (w : l.sum = 5 ∨ l.sum = 8)
    (p : ∀ i ∈ l, 0 < i) :
    reduce 2 (outer Q e₀ l) = v (l.map q).prod := by
  have hr := apply_outer Q l.reverse (by simpa using p) e₀
  rw [List.reverse_reverse] at hr
  rw [← hr]
  change reduce 2 (fiberWord l.reverse) = _
  rw [h l.reverse (by simpa using w) (by simpa using p),List.map_reverse,List.prod_reverse]

/-- 逆級数の 7 次係数に Q₁ を掛けた展開を、法 2 の実現の中で並べ替える。 -/
theorem rank_of_realization
    (top : ∀ m : List ℕ, m.sum = 8 → (∀ i ∈ m, 0 < i) →
      v (m.map q).prod = topWord U m) :
    topWord U c8 = sumTop U rankTerms := by
  have valid : ∀ l ∈ compositions 7,
      (l ++ [1]).sum = 8 ∧ (∀ i ∈ l ++ [1], 0 < i) ∧
      (sortedWithC l).sum = 8 ∧ (∀ i ∈ sortedWithC l, 0 < i) := by decide +kernel
  apply rank_from_words
  intro l hl
  obtain ⟨w,p,w',p'⟩ := valid l hl
  have eq : outer Q e₀ (l ++ [1]) = outer Q (Q 1 e₀) l := by
    rw [outer,List.foldr_append]
    rfl
  rw [← eq,realize_outer q v h _ (Or.inr w) p,← top _ w' p',sortedWithC,
    ((List.perm_insertionSort (· ≤ ·) (1 :: l)).map q).prod_eq]
  simp [mul_comm]

/-- 余次元 5 の任意の語は、法 2 の類として七つの分割のいずれかに一致する。 -/
theorem five_mod_words (x : CH Gr.fiber 0) (hx : Word Q 5 x) :
    ∃ l ∈ fiveLists, reduce 2 x = reduce 2 (fiberWord l) := by
  have valid : ∀ l ∈ compositions 5, l.sum = 5 ∧ (∀ i ∈ l, 0 < i) ∧
      l.insertionSort (· ≤ ·) ∈ fiveLists := by decide +kernel
  have wt : ∀ l ∈ fiveLists, l.sum = 5 ∧ (∀ i ∈ l, 0 < i) := by decide
  obtain ⟨l,hl,rfl⟩ := word_composition hx
  obtain ⟨w,p,hs⟩ := valid l hl
  obtain ⟨w',p'⟩ := wt _ hs
  refine ⟨_,hs,?_⟩
  rw [realize_outer q v h _ (Or.inl w) p,h _ (Or.inl w') p',
    ((List.perm_insertionSort (· ≤ ·) l).map q).prod_eq]

#print axioms rank_of_realization
#print axioms five_mod_words
end H4.Stacks433.Two
end
