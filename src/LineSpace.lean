import ColumnBand

/-!
# Vector-valued sections over a polynomial line
-/

noncomputable section
namespace Kap15.Section
open Submodule Hilbert Hilbert.Graded Polynomial
open scoped Pointwise

variable {E ι κ M : Type} [Field E] [AddCommGroup M] [Module E M]
    [Module E[X] M] [IsScalarTower E E[X] M]

def lineSpace (E : Type) [Field E] [Module E M] [Module E[X] M] [IsScalarTower E E[X] M]
    (a : κ → M) (n : ℕ) : Submodule E M :=
  Single.coord E ^ n • span E (Set.range a)

variable {a : κ → M} {n : ℕ}

theorem lineSpace_le {U : Submodule E M} :
    lineSpace E a n ≤ U ↔ ∀ j (p : E[X]), p.natDegree ≤ n → p • a j ∈ U := by
  simp only [lineSpace,span_range_eq_iSup,Submodule.smul_iSup,iSup_le_iff,by_vector,
    map_le_iff_le_comap]
  constructor
  · exact fun h j p hp => h j ((Single.poly E).mem.mpr hp)
  · exact fun h j p hp => h j p ((Single.poly E).mem.mp hp)

theorem section_mem {p : E[X]} (a : κ → M) (j : κ) (hp : p.natDegree ≤ n) :
    p • a j ∈ lineSpace E a n := lineSpace_le.mp le_rfl _ _ hp

theorem generator_mem (E : Type) [Field E] [Module E M] [Module E[X] M] [IsScalarTower E E[X] M]
    (a : κ → M) (j : κ) (n : ℕ) : a j ∈ lineSpace E a n := by
  simpa only [one_smul] using
    (section_mem (p := (1 : E[X])) (n := n) a j (by simp))

theorem lineSpace_fg [Fintype κ] (E : Type) [Field E] [Module E M] [Module E[X] M]
    [IsScalarTower E E[X] M] (a : κ → M) (n : ℕ) : (lineSpace E a n).FG := by
  have he : lineSpace E a n = band (Single.coord E) (fun _ => 0) a Finset.univ n := by
    simp [lineSpace,span_range_eq_iSup,Submodule.smul_iSup,band]
  rw [he]
  exact band_fg (Single.poly E).fg

def copies (E : Type) [Field E] [Module E M] [Module E[X] M] [IsScalarTower E E[X] M]
    (a : κ → M) (n : ℕ) : κ × Fin (n+1) → M :=
  fun u => (X : E[X])^(u.2 : ℕ) • a u.1

theorem lineSpace_eq (E : Type) [Field E] [Module E M] [Module E[X] M]
    [IsScalarTower E E[X] M] (a : κ → M) (n : ℕ) :
    lineSpace E a n = span E (Set.range (copies E a n)) := by
  apply le_antisymm
  · apply lineSpace_le.mpr
    intro j p hp
    rw [p.as_sum_range_C_mul_X_pow,Finset.sum_smul]
    apply sum_mem
    intro k hk
    have hk' : k < n+1 := by have := Finset.mem_range.mp hk;omega
    rw [mul_smul,show C (p.coeff k) = algebraMap E E[X] (p.coeff k) from rfl,
      IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ (subset_span ⟨(j,⟨k,hk'⟩),rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨⟨j,k⟩,rfl⟩
    exact section_mem (p := (X : E[X])^(k:ℕ)) a j (by
      rw [natDegree_X_pow];exact Nat.le_of_lt_succ k.isLt)

omit [Module E[X] M] [IsScalarTower E E[X] M] in
theorem generated_bound [Fintype κ] {f : M →+ M} {σ : E →+* E}
    (h : ∀ c : E, ∀ x : M, f (c • x) = σ c • f x) (v : κ → M) :
    Module.finrank E (span E (Set.range (f ∘ v))) ≤ Module.finrank E (span E (Set.range v)) := by
  classical
  obtain ⟨J,i,hi,he,hb⟩ := exists_linearIndependent' E v
  let _ : Fintype J := Fintype.ofInjective i hi
  let B := span E (Set.range (f ∘ (v ∘ i)))
  have hh : span E (Set.range (f ∘ v)) ≤ B := by
    refine span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    have hm : v j ∈ span E (Set.range (v ∘ i)) := he.symm ▸ subset_span (Set.mem_range_self j)
    change f (v j) ∈ B
    generalize v j = x at hm ⊢
    induction hm using span_induction with
    | mem x hx =>
      obtain ⟨k,rfl⟩ := hx
      exact subset_span ⟨k,rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add];exact add_mem hx hy
    | smul r x _ hx => rw [h];exact B.smul_mem _ hx
  have : Module.Finite E B := Module.Finite.iff_fg.mpr (fg_span (Set.finite_range _))
  rw [←he,finrank_span_eq_card hb]
  exact (Submodule.finrank_mono hh).trans (finrank_range_le_card (f ∘ (v ∘ i)))

end Kap15.Section
#print axioms Kap15.Section.generated_bound
#print axioms Kap15.Section.lineSpace_eq
