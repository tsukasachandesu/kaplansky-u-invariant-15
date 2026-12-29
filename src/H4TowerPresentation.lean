import H4TowerPart

/-! # 有限最小生成系と斉次な関係加群 -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]

theorem minimal_family {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (s : Set M) :
    ∃ (J : Type) (_ : Fintype J) (g : J → M),
      (∀ j, g j ∈ s) ∧ LinearMap.range (Fintype.linearCombination R g) = Submodule.span R s ∧
      ∀ v ∈ LinearMap.ker (Fintype.linearCombination R g), ∀ j, ¬ IsUnit (v j) := by
  classical
  let good : Set (Finset M) := {t | ↑t ⊆ s ∧ Submodule.span R s = Submodule.span R (t : Set M)}
  have ne : good.Nonempty := (Submodule.fg_span_iff_fg_span_finset_subset s).mp
    (IsNoetherian.noetherian _)
  obtain ⟨t,⟨ht,he⟩,min⟩ := WellFoundedLT.exists_minimal
    (inferInstance : WellFoundedLT (Finset M)) good ne
  refine ⟨t,inferInstance,Subtype.val,fun i => ht i.property,?_,?_⟩
  · rw [Fintype.range_linearCombination,Subtype.range_val,he]
  intro v hv j hj
  let L := Submodule.span R (↑(t.erase j.val) : Set M)
  have hx : (j : M) ∈ L := by
    apply (L.smul_mem_iff_of_isUnit hj).mp
    have hmem : ∑ i ∈ Finset.univ.erase j, v i • (i : M) ∈ L := by
      apply L.sum_mem
      intro i hi
      apply L.smul_mem
      apply Submodule.subset_span
      exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp hi).1 (Subtype.ext e),i.property⟩
    rw [LinearMap.mem_ker,Fintype.linearCombination_apply] at hv
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),hv,zero_sub] at hmem
    exact (L.neg_mem_iff).mp hmem
  have sub : (↑(t.erase j.val) : Set M) ⊆ s := fun x h => ht (Finset.erase_subset j.val t h)
  have hgood : t.erase j.val ∈ good := by
    refine ⟨sub,le_antisymm ?_ (Submodule.span_mono sub)⟩
    rw [he]
    apply Submodule.span_le.mpr
    intro x h
    by_cases eq : x = j.val
    · rwa [eq]
    exact Submodule.subset_span (Finset.mem_erase.mpr ⟨eq,h⟩)
  exact Finset.notMem_erase _ _ (min hgood (Finset.erase_subset _ _) j.property)

variable {q : P K} {I J : Type} {w : I → ℕ} {u : J → ℕ}

def Graded (w : I → ℕ) (N : Submodule (A q) (I → A q)) : Prop :=
  ∀ n : ℤ, ∀ x ∈ N, cut w n x ∈ N

def MinimalKernel (N : Submodule (A q) (I → A q)) : Prop :=
  ∀ x ∈ N, ∀ i, constantCoeff (x i).re = 0

variable {N : Submodule (A q) (I → A q)}

theorem Graded.span_forms [Fintype I] (h : Graded w N) :
    Submodule.span (A q) {x | x ∈ N ∧ ∃ n : ℕ, Form w n x} = N := by
  refine N.span_eq_of_le (fun x hx => hx.1) ?_
  intro x hx
  obtain ⟨d,hd⟩ := cut_sum w x
  rw [←hd]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.subset_span ⟨h _ _ hx,i,form_cut w _ _⟩

theorem cut_map [Fintype J] (hq : Pure 2 q) {g : J → I → A q}
    (hg : ∀ j, Form w (u j) (g j)) (v : J → A q) (n : ℤ) :
    cut w n (Fintype.linearCombination (A q) g v) =
      Fintype.linearCombination (A q) g (cut u n v) := by
  rw [Fintype.linearCombination_apply,map_sum,Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl (fun i _ => cut_smul hq (hg i) _ _)

theorem Graded.minimal (h : Graded w N)
    (hunit : ∀ x ∈ N, ∀ i, ¬ IsUnit (x i)) : MinimalKernel N := by
  intro x hx i
  by_contra ne
  have eq : cut w (w i) x i =
      algebraMap (P K) (A q) (C (constantCoeff (x i).re)) := by
    change layer ((w i:ℤ)-w i) (x i) = _
    rw [sub_self,QuadraticAlgebra.algebraMap_eq]
    apply QuadraticAlgebra.ext
    · simp [layer,part,constantCoeff_eq]
    · simp [layer,part]
  apply hunit _ (h _ _ hx) i
  rw [eq]
  exact ((isUnit_iff_ne_zero.mpr ne).map C).map _

theorem presentation [Fintype I] (hq : Pure 2 q) (h : Graded w N) :
    ∃ (J : Type) (_ : Fintype J) (u : J → ℕ) (g : J → I → A q),
      (∀ j, Form w (u j) (g j)) ∧ LinearMap.range (Fintype.linearCombination (A q) g) = N ∧
      Graded u (LinearMap.ker (Fintype.linearCombination (A q) g)) ∧
      MinimalKernel (LinearMap.ker (Fintype.linearCombination (A q) g)) := by
  have : IsNoetherianRing (A q) := IsNoetherianRing.of_finite (P K) _
  obtain ⟨J,inst,g,mem,r,hu⟩ := minimal_family (R:=A q)
    {x | x ∈ N ∧ ∃ n : ℕ, Form w n x}
  choose u hg using fun j => (mem j).2
  have gr : Graded u (LinearMap.ker (Fintype.linearCombination (A q) g)) := by
    intro n v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← cut_map hq hg,hv,map_zero]
  exact ⟨J,inst,u,g,hg,r.trans h.span_forms,gr,gr.minimal hu⟩

#print axioms minimal_family
#print axioms presentation
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
