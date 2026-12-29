import RankParity

/-! A finite-dimensional subspace containing one over its own coordinate field. -/
namespace Kap15.Hilbert
open Module Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F L : Type} [Field F] [Field L] [Algebra F L] {V : Submodule F L}

theorem adjoin_as_powers (h1 : 1 ≤ V) {z : L}
    (h : z ∈ Algebra.adjoin F (V : Set L)) : ∃ m : ℕ, z ∈ V^m := by
  have hc : Algebra.adjoin F (V : Set L) ≤ homogeneousChart V (Submodule.one_le.mp h1) := by
    apply Algebra.adjoin_le
    intro x hx
    exact ⟨1,by simpa using (show x ∈ V from hx)⟩
  obtain ⟨m,hm⟩ := hc h
  exact ⟨m,by simpa using hm⟩

theorem coordinate_base (hv : V.FG) (h1 : 1 ≤ V) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Algebra E L)
      (_ : IsScalarTower F E L) (W : Submodule F E),
      W.FG ∧ 1 ≤ W ∧ Generates W ∧
      W.map (IsScalarTower.toAlgHom F E L).toLinearMap = V := by
  let E := IntermediateField.adjoin F (V : Set L)
  let j := IsScalarTower.toAlgHom F E L
  let W := V.comap j.toLinearMap
  have he : W.map j.toLinearMap = V := by
    apply Submodule.map_comap_eq_of_le
    intro x hx
    exact ⟨⟨x,IntermediateField.subset_adjoin F _ hx⟩,rfl⟩
  have hi : Function.Injective j := j.injective
  have hW : W.FG := by
    apply Submodule.fg_of_fg_map_injective (f := j.toLinearMap) hi
    rwa [he]
  have hW1 : 1 ≤ W := by
    rw [Submodule.one_le]
    change j 1 ∈ V
    rw [map_one]
    exact Submodule.one_le.mp h1
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,W,hW,hW1,?_,he⟩
  intro a
  by_cases hz : a = 0
  · exact ⟨0,0,1,zero_mem _,by simp,one_ne_zero,by rw [hz,zero_mul]⟩
  have hmem : j a ∈ E := a.property
  obtain ⟨r,hr,s,hs,heq⟩ := IntermediateField.mem_adjoin_iff_div.mp hmem
  have hsn : s ≠ 0 := by
    intro h
    rw [h,div_zero] at heq
    exact hz (hi (heq.trans (map_zero _).symm))
  obtain ⟨m,hm⟩ := adjoin_as_powers h1 hr
  obtain ⟨n,hn⟩ := adjoin_as_powers h1 hs
  rw [←he,←Submodule.map_pow] at hm hn
  obtain ⟨u,hu,rfl⟩ := hm
  obtain ⟨v,hv,rfl⟩ := hn
  refine ⟨m+n,u,v,power_grows hW1 (Nat.le_add_right m n) hu,
    power_grows hW1 (Nat.le_add_left n m) hv,?_,hi ?_⟩
  · intro h
    exact hsn (show j v = 0 by rw [h,map_zero])
  · rw [map_mul]
    exact (eq_div_iff hsn).mp heq

#print axioms coordinate_base
end Kap15.Hilbert
