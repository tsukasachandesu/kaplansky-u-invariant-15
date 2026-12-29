import Mathlib

/-!
# Clearing denominators in a filtered span

For W ⊆ E giving rise to the field E by fractions, the coefficients
of any finite list of vectors in the E-span of S can be put into
one homogeneous piece W^k after multiplication by a common scalar.
-/

namespace Kap15.Hilbert
open scoped Pointwise
open Module Submodule
variable {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
variable {W : Submodule F E} {S : Submodule F L}

theorem coefficient_step {m n : ℕ} {x : L} {a : E}
    (ha : a ∈ W^m) (hx : x ∈ W^n • S) : a • x ∈ W^(m+n) • S := by
  rw [pow_add]
  rw [show W^m * W^n = W^m • W^n by rfl,Submodule.smul_assoc]
  exact smul_mem_smul ha hx

theorem clear_one (h1 : 1 ≤ W)
    (hfrac : ∀ a : E, ∃ (n : ℕ) (u v : E), u ∈ W^n ∧ v ∈ W^n ∧ v ≠ 0 ∧ a * v = u)
    {x : L} (hx : x ∈ span E (S : Set L)) :
    ∃ (k : ℕ) (d : E), d ∈ W^k ∧ d ≠ 0 ∧ d • x ∈ W^k • S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact ⟨1,1,by rw [pow_one];exact Submodule.one_le.mp h1,one_ne_zero,
      by rw [pow_one];exact smul_mem_smul (Submodule.one_le.mp h1) hx⟩
  | zero => exact ⟨1,1,by rw [pow_one];exact Submodule.one_le.mp h1,one_ne_zero,
      by rw [smul_zero];exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,a,ha,ha₀,hea⟩ := hx
    obtain ⟨n,b,hb,hb₀,heb⟩ := hy
    refine ⟨m+n,a*b,by rw [pow_add]; exact mul_mem_mul ha hb,mul_ne_zero ha₀ hb₀,?_⟩
    rw [smul_add]
    apply Submodule.add_mem
    · rw [mul_comm,mul_smul,Nat.add_comm]
      exact coefficient_step hb hea
    · rw [mul_smul]
      exact coefficient_step ha heb
  | smul c x _ hx =>
    obtain ⟨n,b,hb,hb₀,heb⟩ := hx
    obtain ⟨m,u,v,hu,hv,hv₀,he⟩ := hfrac c
    refine ⟨m+n,v*b,by rw [pow_add];exact mul_mem_mul hv hb,mul_ne_zero hv₀ hb₀,?_⟩
    rw [smul_comm,mul_smul,←mul_smul c v,he]
    exact coefficient_step hu heb

theorem clear_many (h1 : 1 ≤ W)
    (hfrac : ∀ a : E, ∃ (n : ℕ) (u v : E), u ∈ W^n ∧ v ∈ W^n ∧ v ≠ 0 ∧ a * v = u)
    (U : Submodule F L) (hu : U.FG) (hs : (U : Set L) ⊆ span E (S : Set L)) :
    ∃ (k : ℕ) (d : E), d ∈ W^k ∧ d ≠ 0 ∧ ∀ x ∈ U, d • x ∈ W^k • S := by
  induction U, hu using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨k,d,hd,hd₀,hx⟩ := clear_one h1 hfrac (hs (Submodule.mem_span_singleton_self x))
    refine ⟨k,d,hd,hd₀,?_⟩
    intro y hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]
    exact smul_mem _ c hx
  | sup U V _ _ hU hV =>
    obtain ⟨m,a,ha,ha₀,hea⟩ := hU (fun _ h => hs (Submodule.mem_sup_left h))
    obtain ⟨n,b,hb,hb₀,heb⟩ := hV (fun _ h => hs (Submodule.mem_sup_right h))
    refine ⟨m+n,a*b,by rw [pow_add];exact mul_mem_mul ha hb,mul_ne_zero ha₀ hb₀,?_⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [smul_add]
    apply Submodule.add_mem
    · rw [mul_comm,mul_smul,Nat.add_comm]
      exact coefficient_step hb (hea x hx)
    · rw [mul_smul]
      exact coefficient_step ha (heb y hy)

end Kap15.Hilbert
