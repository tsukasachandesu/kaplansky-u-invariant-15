import H4Work09Direct
import H4FlagPlaneProduct

/-! # 試験束の整数交点の展開と消滅
列は因子 c, e₂, …, e₈ の添字を 1 だけ下げて記録する。
各高次因子は 2 倍して通常の Chern 類にし、割り算は整数の次数でのみ行う。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Flag
open H4.Work.T04 H4.Work.T04.Hyperplane
open H4.Work.FlagProbe.Plane
namespace H4.Work.T09.Direct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def factors : Fin 20 → List ℕ :=
  ![[1],[0,0],
    [4],[0,3],[1,2],[0,0,2],[0,0,0,1],[0,0,0,0,0],
    [7],[0,6],[1,5],[2,4],[0,0,5],[0,1,4],[0,2,3],
    [0,0,0,4],[0,0,1,3],[0,0,0,0,3],[0,0,0,1,2],[0,0,0,0,0,2]]

/-- (1+h t)(1+k t)/((1-h t)(1-k t)) の t^n h^(n-i) k^i の係数。 -/
def wt (n i : ℕ) : ℤ := if n = 0 then 1 else if i = 0 ∨ i = n then 2 else 4

def scale : List ℕ → ℤ
  | [] => 1
  | p :: l => (if p = 0 then 1 else 2) * scale l

theorem scale_ne (l : List ℕ) : scale l ≠ 0 := by
  induction l with
  | nil => simp [scale]
  | cons p l ih => rw [scale]; exact mul_ne_zero (by split <;> decide) ih

/-- 唯一残り得る ξ の最高次数の係数。t は既に右因子から取った次数。 -/
def coeffAt (b : ℕ) : List ℕ → ℕ → ℤ
  | [], t => if t = b then 1 else 0
  | p :: l, t => ∑ j ∈ Finset.range (p+1), wt p j * coeffAt b l (t+j)

theorem sizes : ∀ i : Fin 20,
    (factors i).sum + (factors i).length = (index i).1 ∧
    (factors i).length = (index i).2.1 ∧ (index i).2.1 ≤ 6 ∧
    (index i).2.1 + (index i).2.2.val ≤ (index i).1 := by decide

set_option maxHeartbeats 4000000 in
theorem leading : ∀ j : Fin 20, ∀ b : Fin 3,
    b.val ≤ (factors j).sum / 2 →
    coeffAt b.val (factors j) 0 = scale (factors j) * lead b (index j).2.2 := by
  decide

variable {A : Type} [AddCommGroup A]

/-- 各因子を C_(p+1)+ξ C_p に展開。ξ が低い項も全て含める。 -/
def expand (f : ℕ → ℕ → ℕ → A) : List ℕ → ℕ → ℕ → ℕ → A
  | [], s, t, r => f s t r
  | p :: l, s, t, r =>
    (∑ j ∈ Finset.range (p+2), wt (p+1) j • expand f l (s+(p+1-j)) (t+j) r) +
    (∑ j ∈ Finset.range (p+1), wt p j • expand f l (s+(p-j)) (t+j) (r+1))

theorem excess_terms {a b : ℕ} (f : ℕ → ℕ → ℕ → A)
    (kill : ∀ s t r, a < s ∨ b < t → f s t r = 0)
    (l : List ℕ) (s t r : ℕ) (h : a+b < s+t+l.sum) :
    expand f l s t r = 0 := by
  induction l generalizing s t r with
  | nil =>
    rw [expand]
    simp only [List.sum_nil] at h
    apply kill
    omega
  | cons p l ih =>
    rw [expand]
    rw [List.sum_cons] at h
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : A)) <;> apply Finset.sum_eq_zero <;> intro i hi <;>
      rw [Finset.mem_range] at hi <;> rw [ih _ _ _ (by omega),smul_zero]

theorem terminal_terms {a b : ℕ} (f : ℕ → ℕ → ℕ → A)
    (kill : ∀ s t r, a < s ∨ b < t → f s t r = 0)
    (l : List ℕ) (s t r : ℕ) (h : a+b = s+t+l.sum) :
    expand f l s t r = coeffAt b l t • f a b (r+l.length) := by
  induction l generalizing s t r with
  | nil =>
    simp only [expand,coeffAt,List.length_nil,List.sum_nil,Nat.add_zero] at *
    by_cases e : t = b
    · rw [if_pos e,e,show s = a by omega,one_smul]
    · rw [if_neg e,zero_smul]; apply kill; omega
  | cons p l ih =>
    rw [List.sum_cons] at h
    rw [expand,coeffAt,Finset.sum_smul]
    have zero : (∑ j ∈ Finset.range (p+2),
        wt (p+1) j • expand f l (s+(p+1-j)) (t+j) r) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [excess_terms f kill _ _ _ _ (by omega),smul_zero]
    rw [zero,zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ih _ _ _ (by omega),mul_smul,List.length_cons,show r+1+l.length = r+(l.length+1) by omega]

#print axioms leading
#print axioms terminal_terms
end H4.Work.T09.Direct
end
