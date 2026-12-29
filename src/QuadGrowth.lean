import ImageGrowth

/-! Leading terms for an affine quadric with one distinguished square root. -/

noncomputable section
namespace Kap15.Hilbert
open Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {V : Submodule F L} {u : L} {d : ℕ}

theorem quad_growth (hv : V.FG) (h : Lead d (growth V) 1)
    (hs : u^2 ∈ V^2) (h0 : u ≠ 0)
    (sep : ∀ n : ℕ, V^(n+1) ⊓ ((F ∙ u) * V^n) = ⊥) :
    Lead d (growth ((F ∙ u) ⊔ V)) 2 := by
  apply Lead.of_shift 1
  have hh := (h.shift 1).add h
  rw [show (1:ℤ)+1=2 by rfl] at hh
  apply hh.congr
  intro n
  have t := dim_sup _ _ (hv.pow (n+1)) ((fg_span_singleton u).mul (hv.pow n))
  rw [sep n, show dim (⊥ : Submodule F L) = 0 by simp [dim],
    add_zero,dim_mul h0,← two_terms hs n] at t
  simpa only [growth, Pi.add_apply, Nat.add_comm 1] using t.symm

theorem quad_bound (hv : V.FG) (h : Lead d (growth V) 0) (hs : u^2 ∈ V^2) :
    Lead d (growth ((F ∙ u) ⊔ V)) 0 := by
  let W := (F ∙ u) ⊔ V
  have hw : W.FG := (fg_span_singleton _).sup hv
  obtain ⟨k,hk⟩ := polynomial_growth hw
  apply Lead.of_shift 1
  have hh := (h.shift 1).add h
  rw [zero_add] at hh
  apply Lead.of_zero_bound ((tail_iff.mp hk).shift 1).poly _ hh
  · intro i; exact Int.natCast_nonneg _
  refine Eventually.of_forall fun n => ?_
  change dim (W^(1+n)) ≤ dim (V^(1+n)) + dim (V^n)
  have t := dim_sup _ _ (hv.pow (n+1)) ((fg_span_singleton u).mul (hv.pow n))
  have hz : dim ((F ∙ u)*V^n) ≤ dim (V^n) := by
    by_cases h0 : u = 0
    · subst u
      rw [span_singleton_eq_bot.mpr rfl, Submodule.bot_mul]
      exact dim_le bot_le (hv.pow n)
    · exact le_of_eq (dim_mul h0 _)
  have hn : 0 ≤ dim (V^(n+1) ⊓ (F ∙ u) * V^n) := Int.natCast_nonneg _
  unfold W
  rw [Nat.add_comm 1, two_terms hs]
  omega

variable {m : ℕ}

def front (z : Fin (m+3) → L) (j : Fin (m+1)) := z j.castSucc.castSucc
def rootCoord (z : Fin (m+3) → L) := z (Fin.castSucc (Fin.last (m+1)))

variable (F) in
def space {n : ℕ} (z : Fin n → L) := span F (Set.range z)

theorem space_fg {n : ℕ} (z : Fin n → L) : (space F z).FG :=
  fg_span (Set.finite_range z)

theorem space_mem {n : ℕ} (z : Fin n → L) (i : Fin n) : z i ∈ space F z :=
  subset_span (Set.mem_range_self i)

theorem space_one {z : Fin (m+3) → L} (hl : z (Fin.last (m+2)) = 1) : 1 ≤ space F z :=
  Submodule.one_le.mpr (hl ▸ (space_mem (F := F) z (Fin.last (m+2))))

theorem space_split {z : Fin (m+3) → L} (hl : z (Fin.last (m+2)) = 1) :
    space F z = (F ∙ rootCoord z) ⊔ affine F (front z) := by
  have h1 : 1 ≤ affine F (front z) := le_sup_left
  have hf : span F (Set.range (front z)) ≤ affine F (front z) := le_sup_right
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hl]
      exact Submodule.one_le.mp (h1.trans le_sup_right)
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact Submodule.mem_sup_left (subset_span (Set.mem_singleton (rootCoord z)))
    · exact Submodule.mem_sup_right (hf (subset_span (Set.mem_range_self k)))
  · refine sup_le (span_le.mpr (Set.singleton_subset_iff.mpr (space_mem z _)))
      (sup_le (space_one hl) (span_le.mpr ?_))
    rintro _ ⟨i,rfl⟩
    exact space_mem z _

theorem root_square {b : Fin (m+3) → F} {z : Fin (m+3) → L}
    (hb : ∀ i, b i ≠ 0) (hl : z (Fin.last (m+2)) = 1)
    (hz : ∑ i, algebraMap F L (b i) * z i ^ 2 = 0) :
    (rootCoord z)^2 ∈ (affine F (front z))^2 := by
  let A := affine F (front z)
  let j := Fin.castSucc (Fin.last (m+1))
  let k := Fin.last (m+2)
  have hh : span F (Set.range (front z)) ≤ A := le_sup_right
  have h0 : 1 ∈ A := Submodule.one_le.mp le_sup_left
  have hk : z k ^2 ∈ A^2 := A.pow_mem_pow (by rwa [show z k = 1 from hl]) 2
  let sum : L := ∑ i : Fin (m+1), algebraMap F L (b i.castSucc.castSucc) * (front z i)^2
  have hsum : sum ∈ A^2 := by
    apply Submodule.sum_mem
    intro i _
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (A.pow_mem_pow (hh (subset_span (Set.mem_range_self i))) 2)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hz
  change sum + algebraMap F L (b j) * z j ^2 + algebraMap F L (b k) * z k ^2 = 0 at hz
  have he : b j • (z j ^2) = -(sum + b k • (z k ^2)) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    linear_combination hz
  change z j ^ 2 ∈ A^2
  rw [← inv_smul_smul₀ (hb j) (z j ^ 2), he]
  exact Submodule.smul_mem _ _ (neg_mem (add_mem hsum (Submodule.smul_mem _ _ hk)))

theorem dependent_zero {b : Fin (m+3) → F} {z : Fin (m+3) → L}
    (hb : ∀ i, b i ≠ 0) (hl : z (Fin.last (m+2)) = 1)
    (hz : ∑ i, algebraMap F L (b i) * z i ^ 2 = 0)
    (h : ¬ Function.Injective (MvPolynomial.aeval (R := F) (front z))) :
    Lead (m+1) (growth (space F z)) 0 := by
  have hz' := affine_dependent _ h
  rw [Fintype.card_fin] at hz'
  rw [space_split hl]
  exact quad_bound (affine_fg _) hz' (root_square hb hl hz)

end Kap15.Hilbert
end
