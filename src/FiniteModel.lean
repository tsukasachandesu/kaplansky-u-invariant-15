import RationalPlace

/-! Spread a finite field extension and a prescribed finite set to a
free algebra of the same rank over a coefficient ring admitting a place. -/

namespace Kap15.Specializes
open Module Submodule
variable {F K E L : Type} [Field F] [Field K] [Field E] [Field L]
    [Algebra F K] [Algebra F E] [Algebra K L]

theorem in_span {ι : Type} [Fintype ι] (b : Basis ι K L)
    (A : Subalgebra F K) {u : L} (h : ∀ i, b.repr u i ∈ A) :
    u ∈ span A (Set.range b) := by
  have he := b.sum_repr u
  rw [← he]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_mem _ (⟨_,h i⟩ : A) (subset_span ⟨i,rfl⟩)

theorem mult_span {A : Subalgebra F K} {ι : Type} (b : ι → L)
    (h : ∀ i j, b i * b j ∈ span A (Set.range b)) {x y : L}
    (hx : x ∈ span A (Set.range b)) (hy : y ∈ span A (Set.range b)) :
    x * y ∈ span A (Set.range b) := by
  let M := span A (Set.range b)
  refine span_induction (p := fun u _ => u*y ∈ M) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    refine span_induction (p := fun u _ => b i*u ∈ M) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j,rfl⟩
      exact h i j
    · rw [mul_zero]; exact M.zero_mem
    · intro u v _ _ hu hv
      rw [mul_add]; exact M.add_mem hu hv
    · intro c u _ hu
      rw [mul_smul_comm]; exact M.smul_mem c hu
  · rw [zero_mul]; exact M.zero_mem
  · intro u v _ _ hu hv
    rw [add_mul]; exact M.add_mem hu hv
  · intro c u _ hu
    rw [smul_mul_assoc]; exact M.smul_mem c hu

set_option maxHeartbeats 850000 in
theorem finite_model [FiniteDimensional K L] (h : Specializes F K E)
    (t : Set L) (ht : t.Finite) :
    ∃ (A : Subalgebra F K) (_ : A →ₐ[F] E) (B : Subalgebra A L),
      t ⊆ B ∧ Nonempty (Basis (Fin (finrank K L)) A B) := by
  let I := Fin (finrank K L)
  let b := Module.finBasis K L
  let u := fun p : I × I => b p.1 * b p.2
  let S := insert (1 : L) (t ∪ Set.range u)
  have hs : S.Finite := (ht.union (Set.finite_range _)).insert _
  let C := fun p : L × I => b.repr p.1 p.2
  obtain ⟨A,hA,⟨ev⟩⟩ := h (C '' (S ×ˢ Set.univ))
    ((hs.prod (Set.finite_univ (α := I))).image C)
  let M := span A (Set.range b)
  have hm {v : L} (hv : v ∈ S) : v ∈ M :=
    in_span b A (fun i => hA ⟨(v,i),⟨hv,Set.mem_univ _⟩,rfl⟩)
  have hm1 : (1 : L) ∈ M := hm (Set.mem_insert _ _)
  have hm2 (i j) : b i * b j ∈ M :=
    hm (Set.mem_insert_of_mem _ (Or.inr ⟨(i,j),rfl⟩))
  let B : Subalgebra A L :=
    { carrier := M
      add_mem' := fun hx hy => M.add_mem hx hy
      zero_mem' := M.zero_mem
      mul_mem' := fun hx hy => mult_span b hm2 hx hy
      one_mem' := hm1
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact M.smul_mem _ hm1 }
  refine ⟨A,ev,B,fun v hv => hm (Set.mem_insert_of_mem _ (Or.inl hv)),?_⟩
  exact ⟨b.restrictScalars A⟩

end Kap15.Specializes
