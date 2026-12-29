import Mathlib

/-! Generic choices over any infinite field, using only lines. -/
namespace Kap15.Hilbert
open Filter Polynomial

variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]

def LineOpen (F : Type) [Field F] [Module F M] (s : Set M) : Prop :=
  ∀ x ∈ s, ∀ y : M, ∀ᶠ t : F in cofinite, x + t • y ∈ s

theorem LineOpen.inter {s u : Set M} (hs : LineOpen F s) (hu : LineOpen F u) :
    LineOpen F (s ∩ u) := fun x h y => (hs x h.1 y).and (hu x h.2 y)

theorem LineOpen.meet [Infinite F] {s u : Set M} (hs : LineOpen F s) (hu : LineOpen F u)
    (xs : s.Nonempty) (xu : u.Nonempty) : (s ∩ u).Nonempty := by
  obtain ⟨x,hx⟩ := xs
  obtain ⟨y,hy⟩ := xu
  have hi : Function.Injective (fun t : F => 1-t) := fun _ _ h => sub_right_injective h
  obtain ⟨t,ht,ht'⟩ := ((hs x hx (y-x)).and
    (hi.tendsto_cofinite.eventually (hu y hy (x-y)))).exists
  refine ⟨_,ht,?_⟩
  change y + (1-t) • (x-y) ∈ u at ht'
  rwa [show x + t • (y-x) = y + (1-t) • (x-y) by module]

def general (F M : Type) [Field F] [Infinite F] [AddCommGroup M] [Module F M] : Filter M where
  sets := {u | ∃ s : Set M, s.Nonempty ∧ LineOpen F s ∧ s ⊆ u}
  univ_sets := ⟨Set.univ,Set.univ_nonempty, fun _ _ _ => Eventually.of_forall (fun _ => trivial),
    Set.Subset.rfl⟩
  sets_of_superset := by
    rintro x y ⟨s,hs,ho,h⟩ hxy
    exact ⟨s,hs,ho,h.trans hxy⟩
  inter_sets := by
    rintro x y ⟨s,hs,ho,h⟩ ⟨t,ht,hp,k⟩
    exact ⟨s ∩ t,ho.meet hp hs ht,ho.inter hp,Set.inter_subset_inter h k⟩

instance general_neBot [Infinite F] : (general F M).NeBot := by
  rw [Filter.neBot_iff]
  intro he
  have h : (∅ : Set M) ∈ general F M := he.symm ▸ (Filter.mem_bot : (∅ : Set M) ∈ ⊥)
  obtain ⟨s,⟨x,hx⟩,_,hs⟩ := h
  exact hs hx

theorem general_event [Infinite F] {P : M → Prop} (h : ∃ x, P x)
    (hp : ∀ x, P x → ∀ y, ∀ᶠ t : F in cofinite, P (x + t • y)) :
    ∀ᶠ x in general F M, P x :=
  ⟨{x|P x},h,hp,Set.Subset.rfl⟩

theorem avoid_zero {p : F[X]} (h : p.eval 0 ≠ 0) :
    ∀ᶠ t : F in cofinite, p.eval t ≠ 0 := by
  have hp : p ≠ 0 := by intro he; simp [he] at h
  exact (finite_setOfPred_isRoot hp).eventually_cofinite_notMem

theorem avoid_quadratic {x : M} {U : Submodule F M} (hx : x ∉ U) (y z : M) :
    ∀ᶠ t : F in cofinite, x + t • y + t^2 • z ∉ U := by
  have he : U.mkQ x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero U).mp h)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero F he
  let f := g.comp U.mkQ
  let p : F[X] := C (f x) + X * C (f y) + X^2 * C (f z)
  have hp : p.eval 0 ≠ 0 := by simpa [p,f] using hg
  filter_upwards [avoid_zero hp] with t ht
  intro hu
  have h : f (x + t • y + t^2 • z) = 0 := by
    unfold f
    rw [LinearMap.comp_apply]
    exact (congrArg g ((Submodule.Quotient.mk_eq_zero U).mpr hu)).trans (map_zero g)
  exact ht (by simpa only [p, eval_add, eval_C, eval_mul, eval_X, eval_pow, map_add, map_smul, smul_eq_mul] using h)

end Kap15.Hilbert
