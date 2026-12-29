import CurveGrowth

/-!
# One simultaneous affine chart for a zero-dimensional section

Each of finitely many affine section rings is finite-dimensional. A
linear function can be chosen to miss all their maximal ideals, since
a vector space over an infinite field is not covered by a finite family
of proper linear subspaces.
-/

namespace Kap15.Curve
open Module
variable {E : Type} [Field E] [Infinite E] {ι : Type} [Finite ι]

theorem avoid_subspaces {W : Type} [AddCommGroup W] [Module E W]
    (w : W) (hw : w ≠ 0) (P : ι → Submodule E W) (hp : ∀ i, P i ≠ ⊤) :
    ∃ v : W, v ≠ 0 ∧ ∀ i, v ∉ P i := by
  classical
  let Q : Option ι → Submodule E W := fun i => Option.elim i ⊥ P
  by_contra! h
  have he : (⋃ i, (Q i : Set W)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x = 0
    · exact Set.mem_iUnion.mpr ⟨none,hx ▸ Submodule.zero_mem _⟩
    obtain ⟨i,hi⟩ := h x hx
    exact Set.mem_iUnion.mpr ⟨some i,hi⟩
  obtain ⟨i,hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ he
  cases i with
  | none =>
    have h' : w ∈ Q none := hi.symm ▸ Submodule.mem_top
    exact hw (show w ∈ (⊥ : Submodule E W) from h')
  | some i => exact hp i hi

theorem simultaneous_units {W : Type} [AddCommGroup W] [Module E W]
    (w : W) (hw : w ≠ 0) {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra E (A i)]
    [∀ i, FiniteDimensional E (A i)] (f : ∀ i, W →ₗ[E] A i)
    (hf : ∀ i, ∃ u, f i u = 1) : ∃ v : W, v ≠ 0 ∧ ∀ i, IsUnit (f i v) := by
  classical
  have : ∀ i, IsArtinianRing (A i) := fun _ => isArtinian_of_tower E inferInstance
  let J := Σ i, MaximalSpectrum (A i)
  let P (j : J) : Submodule E W :=
    (j.2.asIdeal.restrictScalars E).comap (f j.1)
  have hp (j : J) : P j ≠ ⊤ := by
    intro h
    obtain ⟨u,hu⟩ := hf j.1
    have he : u ∈ P j := by rw [h];exact Submodule.mem_top
    change f j.1 u ∈ j.2.asIdeal at he
    rw [hu] at he
    exact j.2.isMaximal.ne_top (j.2.asIdeal.eq_top_of_isUnit_mem he isUnit_one)
  obtain ⟨v,hv,hv'⟩ := avoid_subspaces w hw P hp
  refine ⟨v,hv,?_⟩
  intro i
  by_contra h
  obtain ⟨I,hI,hi⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr h)
  exact hv' ⟨i,⟨I,hI⟩⟩ hi

variable {L : Type} [Field L] [Algebra E L] {V : Submodule E L} {r N : ℕ}

theorem generic_axis (hV : V.FG) (h : V) (hh : h.val ≠ 0)
    (hg : Growth V r N) (s : ι → Axis V) :
    ∃ g : Axis V, ∀ i, IsUnit ((s i).proj h ((s i).linear ⟨g.val,g.mem⟩)) := by
  have : ∀ i, FiniteDimensional E ((s i).Cut h) := fun i => (s i).finite_cut h hV hh hg
  let f (i : ι) := ((s i).proj h).toLinearMap.comp (s i).linear
  have hf (i) : ∃ u, f i u = 1 := by
    refine ⟨⟨(s i).val,(s i).mem⟩,?_⟩
    change (s i).proj h _ = 1
    rw [Axis.linear_self,map_one]
  obtain ⟨v,hv,hv'⟩ := simultaneous_units (A := fun i => (s i).Cut h)
    h (fun hz => hh (by rw [hz];rfl)) f hf
  exact ⟨⟨v.val,v.property,fun hz => hv (Subtype.ext hz)⟩,hv'⟩

end Kap15.Curve
