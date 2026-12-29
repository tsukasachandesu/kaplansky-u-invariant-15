import H4Eq8Double
import Mathlib.Tactic.FieldSimp

/-! # Matching pivots for the product-and-square row

The mixed pair and the square factor may initially use unrelated pivots.
A degree-three identity supplies an aligned pivot on the entire window.
-/
namespace H4.LM.Corrected.Pencil.Diagonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {k L : Type} [Field k] [Field L]
variable {ι : Type} {w : ι → ℤ} {v : ι → L} {a b : ι} {r : Pair w}

def Aligned (r : Pair w) (a b : ι) : Prop :=
  (r.1.1 = a ∧ r.2.1 = b) ∨ (r.1.1 = b ∧ r.2.1 = a)

theorem Aligned.mul (h : Aligned r a b) (v : ι → L) : v r.1 * v r.2 = v a * v b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact mul_comm _ _

theorem Aligned.parity (h : Aligned r a b) : w a % 2 ≠ w b % 2 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [r.1.property,r.2.property] <;> decide

theorem pair_of_ne {l m : ι} (h : w l % 2 ≠ w m % 2) : ∃ t : Pair w, Aligned t l m := by
  by_cases e : w l % 2 = 0
  · exact ⟨(⟨l,e⟩,⟨m,by omega⟩),Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(⟨m,by omega⟩,⟨l,by omega⟩),Or.inr ⟨rfl,rfl⟩⟩

/-- A Segre coordinate gives a unit aligned pivot, by an identity of ratios. -/
theorem realign (s : Pair w × ι) (h : nextRow v w s ≠ 0) :
    ∃ (t : Pair w) (b : ι) (u : Pair w × ι), Aligned t s.2 b ∧
      (nextRow v w (t,s.2) / nextRow v w s)^2 * (nextRow v w u / nextRow v w s) = 1 := by
  obtain ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,l⟩ := s
  change v i * v j * v l ^ 2 ≠ 0 at h
  have ni : v i ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have nj : v j ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have nl : v l ≠ 0 := fun e => h (by rw [e]; simp)
  by_cases e : w l % 2 = 0
  · refine ⟨(⟨l,e⟩,⟨j,hj⟩),j,((⟨i,hi⟩,⟨j,hj⟩),i),Or.inl ⟨rfl,rfl⟩,?_⟩
    dsimp [nextRow]
    field_simp
  · have el : w l % 2 = 1 := by omega
    refine ⟨(⟨i,hi⟩,⟨l,el⟩),i,((⟨i,hi⟩,⟨j,hj⟩),j),Or.inr ⟨rfl,rfl⟩,?_⟩
    dsimp [nextRow]
    field_simp

variable [Algebra k L]

theorem lower_range (k : Type) [Field k] [Algebra k L] (S : Set L)
    (h : Aligned r a b) (ha : v a ≠ 0) (hb : v b ≠ 0) :
    Algebra.adjoin k (S ∪ Set.range (fun t => nextRow v w t / nextRow v w (r,a))) =
    Algebra.adjoin k (lower S v w a b) := by
  have hn := mul_ne_zero ha hb
  apply le_antisymm <;> apply Algebra.adjoin_le
  · rintro x (hx|⟨⟨t,l⟩,rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    simp only [nextRow,h.mul v,mul_div_mul_comm]
    refine mul_mem (Algebra.subset_adjoin (Or.inl (Or.inr ?_))) (Algebra.subset_adjoin (Or.inr ⟨l,rfl⟩))
    exact ⟨t.1,t.2,by rw [t.1.property,t.2.property]; decide,(mul_div_mul_comm ..).symm⟩
  · apply Set.Subset.trans _ (Algebra.subset_adjoin (R := k))
    rintro x ((hx|⟨l,m,hm,rfl⟩)|⟨l,rfl⟩)
    · exact Or.inl hx
    · obtain ⟨t,ht⟩ := pair_of_ne hm
      refine Or.inr ⟨(t,a),?_⟩
      simp only [nextRow,ht.mul v,h.mul v,mul_div_mul_right _ _ (pow_ne_zero 2 ha)]
    · refine Or.inr ⟨(r,l),?_⟩
      simp only [nextRow,h.mul v,mul_div_mul_left _ _ hn]

theorem graph_range (k : Type) [Field k] [Algebra k L] (S : Set L)
    (h : Aligned r a b) (v : ι → L) :
    let R := Set.range (fun l => v l / v a)
    let H := Set.range (fun t : Pair w => (v t.1 * v t.2) / (v r.1 * v r.2))
    Algebra.adjoin k (↑(Algebra.adjoin k (S ∪ R)) ∪ H : Set L) =
      Algebra.adjoin k (lower S v w a b ∪ R) := by
  intro R H
  let T := Algebra.adjoin k (S ∪ R)
  have eq : Algebra.adjoin k (↑T : Set L) = T := Algebra.adjoin_eq T
  apply le_antisymm
  · rw [Algebra.adjoin_union,eq]
    apply sup_le (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)
    · rintro x (hx|hx)
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inr hx
    · rintro _ ⟨t,rfl⟩
      refine Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨t.1,t.2,?_,?_⟩)))
      · rw [t.1.property,t.2.property]; decide
      · simp only [h.mul v]
  · have sub : T ≤ Algebra.adjoin k (↑T ∪ H : Set L) := by
      rw [Algebra.adjoin_union,eq]; exact le_sup_left
    have var (l : ι) : v l / v a ∈ T := Algebra.subset_adjoin (Or.inr ⟨l,rfl⟩)
    apply Algebra.adjoin_le
    rintro x (((hx|⟨l,m,hm,rfl⟩)|⟨l,rfl⟩)|hx)
    · exact sub (Algebra.subset_adjoin (Or.inl hx))
    · obtain ⟨t,ht⟩ := pair_of_ne hm
      refine Algebra.subset_adjoin (Or.inr ⟨t,?_⟩)
      simp only [ht.mul v,h.mul v]
    · simp only [← div_pow]
      exact sub (pow_mem (var l) 2)
    · exact sub (Algebra.subset_adjoin (Or.inr hx))

#print axioms Aligned.mul
#print axioms Aligned.parity
#print axioms pair_of_ne
#print axioms realign
#print axioms lower_range
#print axioms graph_range
end H4.LM.Corrected.Pencil.Diagonal
