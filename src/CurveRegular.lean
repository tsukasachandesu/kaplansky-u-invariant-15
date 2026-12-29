import CurvePowers

/-!
# Regularity in high degree

For a pair of sections generating in large degree, the dimensions in
the Koszul complex force exactness in the middle. Multiplication by
the second section is then injective modulo the first, in high degree.
-/

namespace Kap15.Curve
open Module
variable {E L : Type} [Field E] [Field L] [Algebra E L] {V : Submodule E L} {r N M : ℕ}
variable (h g : V)

noncomputable def pairMap (n : ℕ) :
    (V^(n+1) : Submodule E L) × (V^(n+1) : Submodule E L) →ₗ[E]
      (V^(n+2) : Submodule E L) :=
  (shift h (n+1)).coprod (shift g (n+1))

noncomputable def relations (n : ℕ) :
    (V^n : Submodule E L) →ₗ[E]
      (V^(n+1) : Submodule E L) × (V^(n+1) : Submodule E L) :=
  (-(shift g n)).prod (shift h n)

theorem pair_surj (n : ℕ) (hc : V^(n+2) ≤ V^(n+1) * pairSpan E h.val g.val) :
    Function.Surjective (pairMap h g n) := by
  intro x
  obtain ⟨a,b,ha,hb,he⟩ := pair_mem.mp (hc x.property)
  exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext he⟩

theorem relations_inj (n : ℕ) (hh : h.val ≠ 0) :
    Function.Injective (relations h g n) :=
  fun _ _ he => shift_injective hh n (congrArg Prod.snd he)

theorem pair_exact (hV : V.FG) (hh : h.val ≠ 0) (hg : Growth V r N)
    (n : ℕ) (hn : N ≤ n) (hc : V^(n+2) ≤ V^(n+1) * pairSpan E h.val g.val) :
    LinearMap.range (relations h g n) = LinearMap.ker (pairMap h g n) := by
  have : ∀ k : ℕ, FiniteDimensional E (V^k : Submodule E L) := powers_finite hV
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change -(z.val * g.val) * h.val + z.val * h.val * g.val = 0
    ring
  rw [LinearMap.finrank_range_of_inj (relations_inj h g n hh)]
  have eq := (pairMap h g n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (pair_surj h g n hc), finrank_top, finrank_prod,
    hg (n+1) (by omega), hg n hn] at eq
  omega

theorem right_regular (hV : V.FG) (hh : h.val ≠ 0) (hg : Growth V r N)
    (n : ℕ) (hn : N ≤ n) (hc : V^(n+2) ≤ V^(n+1) * pairSpan E h.val g.val)
    {x y : L} (hx : x ∈ V^(n+1)) (hy : y ∈ V^(n+1)) (he : x * g.val = y * h.val) :
    ∃ u : L, u ∈ V^n ∧ u * h.val = x := by
  have hk : (⟨-y,Submodule.neg_mem _ hy⟩,⟨x,hx⟩) ∈ LinearMap.ker (pairMap h g n) := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change (-y) * h.val + x * g.val = 0
    rw [he,neg_mul,neg_add_cancel]
  rw [← pair_exact h g hV hh hg n hn hc] at hk
  obtain ⟨u,hu⟩ := hk
  exact ⟨u.val,u.property,congrArg (fun z => Subtype.val (Prod.snd z)) hu⟩

theorem descent (hV : V.FG) (hh : h.val ≠ 0) (hg : Growth V r N)
    (hc : ∀ m ≥ M, V^(m+1) ≤ V^m * pairSpan E h.val g.val)
    (n : ℕ) (hn : N ≤ n) (hm : M ≤ n)
    {x : L} (hx : x ∈ V^(n+1)) (k : ℕ) {y : L} (hy : y ∈ V^(n+k))
    (he : x * g.val^k = y * h.val) :
    ∃ u : L, u ∈ V^n ∧ u * h.val = x := by
  induction k generalizing y with
  | zero => exact ⟨y,hy,by simpa using he.symm⟩
  | succ k ih =>
    have hx' : x * g.val^k ∈ V^(n+k+1) := by
      rw [Nat.add_right_comm n k 1]
      exact pow_product hx (V.pow_mem_pow g.property k)
    rw [pow_succ,← mul_assoc] at he
    obtain ⟨z,hz,ez⟩ := right_regular h g hV hh hg (n+k) (by omega)
      (hc (n+k+1) (by omega)) hx' hy he
    exact ih hz ez.symm

end Kap15.Curve
