import BasisColumn

/-!
# Full minors and a change of coordinates
-/

namespace Kap15.Section
open Submodule Matrix
variable {R K : Type} [CommRing R] [Field K]
    {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem spanning_minor [Nontrivial R] {v : κ → ι → R}
    (hv : span R (Set.range v) = ⊤) : ∃ σ, minor v σ ≠ 0 := by
  classical
  by_contra! h
  have hz (s : Finset ι) (A : Matrix ι ι R) (ha : ∀ i ∉ s, A i ∈ Set.range v) :
      A.det = 0 := by
    induction s using Finset.induction_on generalizing A with
    | empty =>
      have he (i) : ∃ j, v j = A i := ha i (Finset.notMem_empty i)
      choose σ hσ using he
      have hm : A = rows v σ := by ext i j;exact congrFun (hσ i).symm j
      exact hm.symm ▸ h σ
    | @insert i s hi ih =>
      have he (u : ι → R) (hu : u ∈ span R (Set.range v)) : Aᵀ.cramer u i = 0 := by
        induction hu using span_induction with
        | mem u hu =>
          rw [cramer_transpose_apply]
          apply ih
          intro k hk
          by_cases heq : k = i
          · subst k;rw [updateRow_self];exact hu
          · rw [updateRow_ne heq];exact ha k (by simp [heq,hk])
        | zero => simp
        | add x y _ _ hx hy => rw [map_add,Pi.add_apply,hx,hy,zero_add]
        | smul r x _ hx => rw [map_smul,Pi.smul_apply,hx,smul_zero]
      have hh := he (A i) (by rw [hv];exact mem_top)
      rw [cramer_transpose_row_self,Pi.single_eq_same] at hh
      exact hh
  exact one_ne_zero (α := R) (by simpa using hz Finset.univ 1 (by simp))

theorem cramer_expansion (v : κ → ι → K) {σ : ι → κ} (hn : minor v σ ≠ 0)
    (j : κ) :
    v j = ∑ i, (minor v (Function.update σ i j) / minor v σ) • v (σ i) := by
  obtain ⟨c,hc,h⟩ := minor_span (j := j) hn (mul_one (minor v σ)).symm
    (fun _ => hn.isUnit.dvd)
  simp only [hc,mul_div_cancel_left₀ _ hn]
  simpa only [one_smul] using h

end Kap15.Section
#print axioms Kap15.Section.spanning_minor
#print axioms Kap15.Section.cramer_expansion
