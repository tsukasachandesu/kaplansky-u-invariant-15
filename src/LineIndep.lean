import LineRank

/-!
# Selecting independent coordinates
-/

namespace Kap15.Line
open Cardinal AlgebraicIndependent
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem select {m k : ℕ} {y : Fin k → L} (hy : m ≤ rk F (Set.range y)) :
    ∃ f : Fin m → Fin k, Function.Injective f ∧ AlgebraicIndependent F (y ∘ f) := by
  obtain ⟨I,hI⟩ := (matroid F L).exists_isBasis (Set.range y) (by simp)
  have hi : AlgebraicIndependent F ((↑) : I → L) := (matroid_isBasis_iff.mp hI).1
  have hc : #(Fin m) ≤ #I := by
    rw [hI.cardinalMk_eq_cRk,mk_fin]
    exact hy
  obtain ⟨e⟩ := (le_def _ _).mp hc
  have he := hi.comp e e.injective
  choose f hf using fun i => (show ∃ j, y j = (e i : L) from hI.subset (e i).property)
  have he' : y ∘ f = ((↑) : I → L) ∘ e := funext hf
  rw [← he'] at he
  exact ⟨f,Function.Injective.of_comp he.injective,he⟩

theorem independent {y : Fin 14 → L} (hy : 14 ≤ rk F (Set.range y)) :
    AlgebraicIndependent F y := by
  obtain ⟨f,hf,ha⟩ := select (m := 14) (by simpa using hy : (↑(14:ℕ) : Cardinal) ≤ rk F (Set.range y))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hh : AlgebraicIndependent F (y ∘ e) := ha
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using
    hh.comp e.symm e.symm.injective

theorem omit_one_aux {n : ℕ} {y : Fin (n+1) → L} (hy : (n : Cardinal) ≤ rk F (Set.range y)) :
    ∃ e : Equiv.Perm (Fin (n+1)), AlgebraicIndependent F (fun i : Fin n => y (e i.succ)) := by
  obtain ⟨f,hf,ha⟩ := select hy
  have ho : ¬ Function.Surjective f := by
    intro h
    have := Fintype.card_le_of_surjective f h
    simp at this
  unfold Function.Surjective at ho
  push Not at ho
  obtain ⟨j,hj⟩ := ho
  let g : Fin (n+1) → Fin (n+1) := Fin.cons (α := fun _ => Fin (n+1)) j f
  have hi : Function.Injective g :=
    Fin.cons_injective_iff.mpr ⟨by rintro ⟨i,he⟩;exact hj i he,hf⟩
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)
  have hs (i : Fin n) : e i.succ = f i := Fin.cons_succ (α := fun _ => Fin (n+1)) j f i
  refine ⟨e,?_⟩
  simp only [hs]
  exact ha

theorem omit_one {y : Fin 14 → L} (hy : 13 ≤ rk F (Set.range y)) :
    ∃ e : Fin 14 ≃ Fin 14, AlgebraicIndependent F (fun i : Fin 13 => y (e i.succ)) :=
  omit_one_aux (n := 13) (by simpa using hy)

end Kap15.Line
