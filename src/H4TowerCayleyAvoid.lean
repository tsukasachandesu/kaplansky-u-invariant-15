import H4TowerCayleyRank

/-! # 試験サイクルの全ての点で直線と部分空間の一致を避ける

Cayley 変換で x が y に写るとする。x + y の非零座標 k を取れば、
各 i ≠ k について独立変数 t(i,k) を他の列の変数で表せる。
-/
noncomputable section
namespace H4.Tower.Cayley
open Kap15.Line Cardinal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

variable {F E L : Type} [Field F] [Field E] [Field L] {n d r : ℕ}

open Finset
variable [Algebra F L] {a x y : Fin n → L} {t : Vars n → L}

def Equation (a : Fin n → L) (t : Vars n → L) (x y : Fin n → L) : Prop :=
  ∀ i, ∑ j, (t (i,j) - t (j,i)) * (x j + y j) = a i * (x i - y i)

theorem Equation.pivot [NeZero (2 : L)] (h : Equation a t x y)
    (ha : ∀ i, a i ≠ 0) (hx : x ≠ 0) : ∃ k, x k + y k ≠ 0 := by
  by_contra! hz
  apply hx
  funext i
  have q := h i
  simp only [hz,mul_zero,sum_const_zero] at q
  have e := sub_eq_zero.mp ((mul_eq_zero.mp q.symm).resolve_left (ha i))
  have z : 2*x i = 0 := by rw [two_mul]; simpa only [← e] using hz i
  exact (mul_eq_zero.mp z).resolve_left (NeZero.ne _)

theorem Equation.column (h : Equation a t x y) {k : Fin n}
    (hk : x k + y k ≠ 0) (B : Subfield L) (ha : ∀ i, a i ∈ B)
    (hx : ∀ i, x i ∈ B) (hy : ∀ i, y i ∈ B) (hr : otherEntries t k ⊆ B) :
    ∀ i j, t (i,j) ∈ B := by
  intro i j
  by_cases eq : j = k
  · subst j
    by_cases ik : i = k
    · subst i; exact hr (Set.mem_insert _ _)
    let f : Fin n → L := fun l => (t (i,l) - t (l,i)) * (x l + y l)
    have hs : (∑ l ∈ univ.erase k, f l) ∈ B := by
      apply B.sum_mem
      intro l hl
      exact B.mul_mem (B.sub_mem (hr (mem_omit _ (mem_erase.mp hl).1)) (hr (mem_omit _ ik)))
        (B.add_mem (hx l) (hy l))
    have he := (Finset.add_sum_erase univ f (mem_univ k)).trans (h i)
    have hfk : f k ∈ B := (eq_sub_of_add_eq he).symm ▸
      B.sub_mem (B.mul_mem (ha i) (B.sub_mem (hx i) (hy i))) hs
    have hv : t (i,k) - t (k,i) ∈ B := by
      simpa only [f, mul_div_cancel_right₀ _ hk] using B.div_mem hfk (B.add_mem (hx k) (hy k))
    simpa using B.add_mem hv (hr (mem_omit k ik))
  · exact hr (mem_omit i eq)

theorem Equation.exclude [NeZero (2 : L)] (h : Equation a t x y)
    (ht : AlgebraicIndependent F t) (ha : ∀ i, a i ≠ 0) (hx : x ≠ 0)
    {s : Set L} (hs : rk F s ≤ ↑d) (small : d+1 < n)
    (ha' : ∀ i, a i ∈ pool F s) (hx' : ∀ i, x i ∈ pool F s)
    (hy : ∀ i, y i ∈ pool F s) : False := by
  obtain ⟨k,hk⟩ := h.pivot ha hx
  have inc := pool_mono F (Set.subset_union_left (s := s) (t := otherEntries t k))
  apply rank_contra ht hs small k
  exact h.column hk _ (fun i => inc (ha' i)) (fun i => inc (hx' i)) (fun i => inc (hy i))
    (Set.subset_union_right.trans (in_pool F _))

theorem Equation.not_span [NeZero (2 : L)] (h : Equation a t x y)
    (ht : AlgebraicIndependent F t) (ha : ∀ i, a i ≠ 0) (hx : x ≠ 0)
    {s : Set L} (hs : rk F s ≤ ↑d) (small : d+r+1 < n)
    (ha' : ∀ i, a i ∈ pool F s) (hx' : ∀ i, x i ∈ pool F s)
    {u : Fin r → Fin n → L} (hu : ∀ i j, u i j ∈ pool F s) :
    y ∉ Submodule.span L (Set.range u) := by
  intro hy
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  have inc := pool_mono F (Set.subset_union_left (s := s) (t := Set.range z))
  apply h.exclude ht ha hx (rank_add hs z) small (fun i => inc (ha' i)) (fun i => inc (hx' i))
  intro j
  rw [← hz, Finset.sum_apply]
  apply Subfield.sum_mem
  exact fun i _ => Subfield.mul_mem _ (in_pool F _ (Or.inr ⟨i,rfl⟩)) (inc (hu i j))

#print axioms Equation.column
#print axioms Equation.not_span
end H4.Tower.Cayley
end
