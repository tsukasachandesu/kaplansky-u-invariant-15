import CurveGrowth

/-!
# Powers of a finite linear system cut by two sections

If a power of each generator belongs to the homogeneous ideal generated
by two sections, so do all elements in sufficiently high degree.
-/

namespace Kap15.Curve
open Module
open scoped Pointwise
variable {E L : Type} [Field E] [Field L] [Algebra E L] {V J A B : Submodule E L}

theorem grow_powers {n : ℕ} (h : A^(n+1) ≤ V^n * J) (ha : A ≤ V)
    (k : ℕ) (hk : n ≤ k) : A^(k+1) ≤ V^k * J := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_right_comm, pow_add A, pow_add V,mul_right_comm (V^n)]
  exact mul_le_mul' h (pow_le_pow_left' ha _)

theorem cover_product (ha : A ≤ V) (hb : B ≤ V) {n i j m : ℕ}
    (h : A^(n+1) ≤ V^n*J) (hi : n < i) (he : i+j=m+1) :
    A^i * B^j ≤ V^m * J := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hk : m = k+j := by omega
  rw [hk,pow_add V,mul_right_comm (V^k)]
  exact mul_le_mul' (grow_powers h ha k (by omega)) (pow_le_pow_left' hb _)

theorem cover_sup (ha : A ≤ V) (hb : B ≤ V) {n l : ℕ}
    (h : A^(n+1) ≤ V^n*J) (g : B^(l+1) ≤ V^l*J) :
    (A ⊔ B)^(n+l+1) ≤ V^(n+l)*J := by
  suffices aux : ∀ k i j : ℕ, i+j+k = n+l+1 →
      A^i * B^j * (A ⊔ B)^k ≤ V^(n+l)*J by
    simpa using aux (n+l+1) 0 0 (by omega)
  intro k
  induction k with
  | zero =>
    intro i j he
    rw [pow_zero,mul_one]
    by_cases hi : n < i
    · exact cover_product ha hb h hi (by omega)
    rw [mul_comm]
    exact cover_product hb ha g (by omega) (by omega)
  | succ k ih =>
    intro i j he
    rw [pow_succ' (A ⊔ B),← mul_assoc,Submodule.mul_sup,Submodule.sup_mul]
    apply sup_le
    · rw [mul_right_comm (A^i),← pow_succ]
      exact ih _ _ (by omega)
    · rw [mul_assoc (A^i),← pow_succ]
      exact ih _ _ (by omega)

theorem cover_generators {s : Finset L} (hs : (s : Set L) ⊆ V)
    (hc : ∀ x ∈ s, ∃ n : ℕ, x^(n+1) ∈ V^n * J) :
    ∃ n : ℕ, (Submodule.span E (s : Set L))^(n+1) ≤ V^n * J := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    simp
  | @insert x s hx ih =>
    have hx₀ : x ∈ V := hs (by simp)
    have hs₀ : (s : Set L) ⊆ V := fun _ he => hs (Finset.mem_insert_of_mem he)
    obtain ⟨n,hn⟩ := hc x (Finset.mem_insert_self _ _)
    obtain ⟨l,hl⟩ := ih hs₀ (fun y hy => hc y (Finset.mem_insert_of_mem hy))
    have hx' : (Submodule.span E ({x} : Set L))^(n+1) ≤ V^n*J := by
      rw [Submodule.span_pow,Set.singleton_pow,Submodule.span_singleton_le_iff_mem]
      exact hn
    refine ⟨n+l,?_⟩
    rw [Finset.coe_insert,Submodule.span_insert]
    exact cover_sup (by rw [Submodule.span_singleton_le_iff_mem]; exact hx₀)
      (Submodule.span_le.mpr hs₀) hx' hl

noncomputable def pairSpan (E : Type) [Field E] {L : Type} [Field L] [Algebra E L]
    (h g : L) : Submodule E L :=
  Submodule.span E {h} ⊔ Submodule.span E {g}

theorem pair_mem {n : ℕ} {h g v : L} :
    v ∈ V^n * pairSpan E h g ↔
      ∃ a b : L, a ∈ V^n ∧ b ∈ V^n ∧ a*h+b*g = v := by
  rw [pairSpan,Submodule.mul_sup,Submodule.mem_sup]
  simp only [Submodule.mem_mul_span_singleton]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,he⟩
    exact ⟨a,b,ha,hb,he⟩
  · rintro ⟨a,b,ha,hb,he⟩
    exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,he⟩

end Kap15.Curve
