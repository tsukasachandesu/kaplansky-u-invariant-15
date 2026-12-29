import LineRank

/-! # 低次元の台と独立変数の比較

一点の剰余体から来る座標の代数的階数を超越次数で抑える。
OpenAI の trdeg_eq_cRk の逆向きを体の像に適用する。
https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Fields/Core.lean
-/
noncomputable section
namespace H4.Tower.Cayley
open Kap15.Line Cardinal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

variable {F E L : Type} [Field F] [Field E] [Field L] {n d r : ℕ}

variable [Algebra F E] [Algebra F L]

theorem rank_range (g : E →ₐ[F] L) : rk F (Set.range g) ≤ Algebra.trdeg F E := by
  apply Matroid.cRk_le_iff.mpr
  intro s hs
  let a : s → E := fun x => (hs.subset x.2).choose
  have h : (g ∘ a) = ((↑) : s → L) := funext fun x => (hs.subset x.2).choose_spec
  have hi : AlgebraicIndependent F (g ∘ a) := by
    rw [h]
    exact AlgebraicIndependent.matroid_indep_iff.mp hs.indep
  exact (AlgebraicIndependent.of_comp g hi).cardinalMk_le_trdeg

theorem rank_add {s : Set L} (h : rk F s ≤ ↑d) (u : Fin r → L) :
    rk F (s ∪ Set.range u) ≤ ↑(d+r) := by
  refine (rk_union F _ _).trans ?_
  rw [Nat.cast_add]
  exact add_le_add h ((rk_card F _).trans (mk_range_le.trans (by simp)))

abbrev Vars (n : ℕ) := Fin n × Fin n

def otherEntries (t : Vars n → L) (k : Fin n) : Set L :=
  insert (t (k,k)) (Set.range fun p : Fin n × {j : Fin n // j ≠ k} => t (p.1,p.2))

omit [Field L] in
theorem mem_omit {t : Vars n → L} (i : Fin n) {j k : Fin n} (ne : j ≠ k) :
    t (i,j) ∈ otherEntries t k := Or.inr ⟨(i,⟨j,ne⟩),rfl⟩

theorem rank_omit (t : Vars n → L) (k : Fin n) : rk F (otherEntries t k) ≤ ↑(n*(n-1)+1) := by
  unfold otherEntries
  refine (rk_insert F _ _).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  refine add_le_add ((rk_card F _).trans (mk_range_le.trans ?_)) le_rfl
  rw [mk_fintype,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_subtype_compl (fun x => x = k)]
  simp

theorem rank_contra {t : Vars n → L} (ht : AlgebraicIndependent F t)
    {s : Set L} (hs : rk F s ≤ ↑d) (small : d+1 < n) (k : Fin n)
    (hp : ∀ i j, t (i,j) ∈ pool F (s ∪ otherEntries t k)) : False := by
  have h : Set.range t ⊆ pool F (s ∪ otherEntries t k) := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact hp i j
  have le := (rk_mono F h).trans ((rk_union F _ _).trans (add_le_add hs (rank_omit t k)))
  rw [rk_indep F ht, mk_fintype, Fintype.card_prod, Fintype.card_fin, ← Nat.cast_add,
    Nat.cast_le] at le
  rw [show n*n = n*(n-1)+n by rw [← Nat.mul_succ,show (n-1).succ = n by omega]] at le
  omega

#print axioms rank_range
#print axioms rank_contra
end H4.Tower.Cayley
end
