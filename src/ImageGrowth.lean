import PolyLead

/-! A proper quotient of a polynomial domain loses its leading term. -/
noncomputable section
namespace Kap15.Hilbert
open Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F : Type} [Field F]

theorem rank_nullity {M N : Type} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (f : M →ₗ[F] N)
    (U : Submodule F M) (hu : U.FG) :
    dim (U.map f) + dim (U ⊓ LinearMap.ker f) = dim U := by
  have := Module.Finite.iff_fg.mpr hu
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict U)
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq U] at h
  have he : (LinearMap.ker (f.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker f := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.property, hw⟩
    · exact fun hm => ⟨⟨v,hm.1⟩,hm.2,rfl⟩
  rw [he] at h
  unfold dim
  exact_mod_cast h

variable {L : Type} [Field L] [Algebra F L]
variable {A : Type} [CommRing A] [Algebra F A] [IsDomain A]

theorem proper_term (f : A →ₐ[F] L) (hf : ¬ Function.Injective f) (V : Submodule F A)
    (hv : V.FG) (cover : ∀ x : A, ∃ n : ℕ, x ∈ V^n) {d : ℕ} {a : ℤ}
    (lead : Lead d (growth V) a) :
    Lead d (growth (V.map f.toLinearMap)) 0 := by
  obtain ⟨x,y,hxy,hne⟩ : ∃ x y, f x = f y ∧ x ≠ y := by
    by_contra! h
    exact hf (fun _ _ => h _ _)
  obtain ⟨k,hk⟩ := cover (x-y)
  have hpoly := polynomial_growth (hv.map f.toLinearMap)
  apply Lead.of_shift k
  have hupper := (lead.shift k).sub lead
  rw [sub_self] at hupper
  have hp : PolyTail (fun n => growth (V.map f.toLinearMap) (k+n)) := by
    obtain ⟨e,he⟩ := hpoly
    exact ((tail_iff.mp he).shift k).poly
  apply Lead.of_zero_bound hp _ hupper
  · intro i
    exact Int.natCast_nonneg _
  refine Eventually.of_forall fun n => ?_
  change dim ((V.map f.toLinearMap)^(k+n)) ≤ dim (V^(k+n)) - dim (V^n)
  rw [← Submodule.map_pow]
  have le : (F ∙ (x-y)) * V^n ≤ V^(k+n) ⊓ LinearMap.ker f.toLinearMap := by
    refine le_inf ?_ ?_
    · rw [pow_add]
      exact Submodule.smul_mono (span_le.mpr (Set.singleton_subset_iff.mpr hk)) le_rfl
    · intro p hp
      obtain ⟨w, _, rfl⟩ := mem_span_singleton_mul.mp hp
      change f ((x-y)*w) = 0
      rw [map_mul,map_sub,hxy,sub_self,zero_mul]
  have hl := dim_le le ((hv.pow (k+n)).of_le inf_le_left)
  rw [dim_mul (sub_ne_zero.mpr hne)] at hl
  have h := rank_nullity f.toLinearMap _ (hv.pow (k+n))
  omega

variable {ι : Type} [Fintype ι]

def affine (F : Type) [Field F] [Algebra F L] (x : ι → L) : Submodule F L :=
  1 ⊔ span F (Set.range x)

theorem affine_map (x : ι → L) :
    (pieces F (Finset.univ : Finset ι)).map (MvPolynomial.aeval x).toLinearMap =
      affine F x := by
  rw [pieces, Submodule.map_sup, Submodule.map_one, Submodule.map_span]
  rw [Finset.coe_univ, Set.image_univ, ← Set.range_comp]
  simp only [affine, Function.comp_def, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X]

theorem affine_fg (x : ι → L) : (affine F x).FG :=
  finite_one.sup (fg_span (Set.finite_range x))

theorem affine_independent (x : ι → L) (hf : Function.Injective (MvPolynomial.aeval (R := F) x)) :
    Lead (Fintype.card ι) (growth (affine F x)) 1 := by
  rw [← affine_map]
  have h := pieces_lead F (Finset.univ : Finset ι)
  rw [Finset.card_univ] at h
  exact h.congr (fun i => (dim_pow_map _ hf i).symm)

theorem affine_dependent (x : ι → L) (hf : ¬ Function.Injective (MvPolynomial.aeval (R := F) x)) :
    Lead (Fintype.card ι) (growth (affine F x)) 0 := by
  rw [← affine_map]
  have h := pieces_lead F (Finset.univ : Finset ι)
  rw [Finset.card_univ] at h
  exact proper_term _ hf _ (pieces_fg _) polynomial_cover h

end Kap15.Hilbert
end
