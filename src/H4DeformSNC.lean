import H4DeformCentre
import H4Work07ModelsKCartier

/-! # Smoothness of a weak-factorisation centre, including disconnected centres -/
open AlgebraicGeometry CategoryTheory Hironaka IsLocalRing TopologicalSpace
open H4.LM WeakFactorisation Desingularization.Blowup
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- The complementary parameters generate the target maximal ideal; Krull's
height bound for the kernel gives the reverse dimension inequality. -/
private theorem regular_target {R S : Type} [CommRing R] [IsRegularLocalRing R]
    [CommRing S] [IsLocalRing S] (g : R →+* S) [IsLocalHom g] (hg : Function.Surjective g)
    {n : ℕ} (z : Fin n → R) (hz : WeakFactorisation.IsRegularSystemOfParameters R n z)
    (T : Finset (Fin n)) (hk : RingHom.ker g = Ideal.span (z '' (T : Set (Fin n)))) :
    IsRegularLocalRing S := by
  classical
  have := isNoetherianRing_of_surjective R S g hg
  have hd := ringKrullDim_le_ringKrullDim_quotient_add_card (T.image z) (by
    rw [ringJacobson_eq_maximalIdeal, ← hz.1, Finset.coe_image]
    exact (Set.image_subset_range _ _).trans Ideal.subset_span)
  rw [Finset.coe_image, ← hk, (RingHom.quotientKerEquivOfSurjective hg).ringKrullDim,
    ← hz.2] at hd
  have hm : maximalIdeal S = Ideal.span (↑(Tᶜ.image (g ∘ z)) : Set S) := by
    have eq : maximalIdeal S = Ideal.map g (maximalIdeal R) := by
      rw [← maximalIdeal_comap g, Ideal.map_comap_of_surjective _ hg]
    rw [eq, ← hz.1, Ideal.map_span, Finset.coe_image, ← Set.range_comp]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.image_subset_range _ _))
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ T
    · have hi0 : g (z i) = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.subset_span ⟨i, hi, rfl⟩)
      rw [Function.comp_apply, hi0]
      exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨i, Finset.mem_compl.mpr hi, rfl⟩
  have hs : (maximalIdeal S).spanFinrank ≤ n - T.card := by
    rw [hm]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by rw [Finset.card_compl, Fintype.card_fin])
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S ?_
  rw [← maximalIdeal_height_eq_ringKrullDim] at hd ⊢
  have ht := Ideal.height_ne_top (maximalIdeal.isMaximal S).ne_top
  generalize (maximalIdeal S).height = d at *
  lift d to ℕ using ht
  have hn : n ≤ d + (T.image z).card := by exact_mod_cast hd
  have hc : (T.image z).card ≤ T.card := Finset.card_image_le
  exact_mod_cast (show (maximalIdeal S).spanFinrank ≤ d by omega)

/-- The scheme-theoretic centre need not be integral: a vanishing germ on it
can be cleared after multiplying by a section invertible at the point. -/
theorem centre_stalk_ker {X : Scheme.{0}} (I : X.IdealSheafData) (z : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap z).hom = stalkIdeal I (I.subschemeι z) := by
  apply le_antisymm
  · intro s hs
    rw [RingHom.mem_ker] at hs
    obtain ⟨U, hx, b, rfl⟩ := X.presheaf.exists_germ_eq s
    obtain ⟨V, hV, hy, hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    rw [← X.presheaf.germ_res_apply (homOfLE hVU) _ hy b] at hs ⊢
    set a := X.presheaf.map (homOfLE hVU).op b
    rw [Scheme.Hom.germ_stalkMap_apply] at hs
    have hW := hV.preimage I.subschemeι
    let := I.subscheme.presheaf.algebra_section_stalk (⟨z, hy⟩ : I.subschemeι ⁻¹ᵁ V)
    have := hW.isLocalization_stalk ⟨z, hy⟩
    obtain ⟨⟨m, hm⟩, hma⟩ := (IsLocalization.map_eq_zero_iff
      (hW.primeIdealOf ⟨z, hy⟩).asIdeal.primeCompl (I.subscheme.presheaf.stalk z)
      ((I.subschemeι.app V).hom a)).mp hs
    obtain ⟨t, rfl⟩ := I.subschemeι_app_surjective ⟨V, hV⟩ m
    have hta : t * a ∈ I.ideal ⟨V, hV⟩ := by
      rw [← I.ker_subschemeι_app ⟨V, hV⟩, RingHom.mem_ker, map_mul]
      exact hma
    have ht : IsUnit ((X.presheaf.germ V _ hy).hom t) := by
      apply isUnit_of_map_unit (I.subschemeι.stalkMap z).hom
      rw [Scheme.Hom.germ_stalkMap_apply]
      exact IsLocalization.map_units (I.subscheme.presheaf.stalk z)
        (⟨_, hm⟩ : (hW.primeIdealOf ⟨z, hy⟩).asIdeal.primeCompl)
    have h := germ_mem_stalkIdeal I _ ⟨V, hV⟩ hy hta
    rw [map_mul] at h
    exact (Ideal.unit_mul_mem_iff_mem _ ht).mp h
  · refine iSup_le ?_
    rintro ⟨U, hx⟩
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, Scheme.Hom.germ_stalkMap_apply]
    rw [← I.ker_subschemeι_app U, RingHom.mem_ker] at ha
    rw [ha, map_zero]

/-- No connectedness or extra smoothness assumption on the SNC centre. -/
theorem smooth_of_snc {k : Type} [Field k] [PerfectField k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {D J : X.IdealSheafData}
    (h : IsSNCCentre D J) : Smooth (J.subschemeι ≫ f) := by
  apply H4.Generic.RegularIAS.smooth_of_regular_stalks
  intro z
  have hx : J.subschemeι z ∈ (J.support : Set X) := by
    rw [← J.range_subschemeι]
    exact Set.mem_range_self _
  obtain ⟨hr, U, hy, n, a, _, T, hp, _, hJ⟩ := h _ hx
  apply regular_target (J.subschemeι.stalkMap z).hom (J.subschemeι.stalkMap_surjective z) _ hp T
  rw [centre_stalk_ker, stalkIdeal_eq_map_germ J _ U hy, hJ, Ideal.map_span, Set.image_image]

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) {D J : V.Y.IdealSheafData}

theorem ambient_of_snc (h : IsSNCCentre D J) :
    ∃ (M : Source p) (π : M.Y ⟶ total V),
      (π ≫ (ambient V).f) = M.f ∧ IsBlowupAlongIdealSheaf π (centreIdeal V J) :=
  exists_ambient_blowup V J (smooth_of_snc (V.f ≫ p) h)

#check @smooth_of_snc
#check @ambient_of_snc
#print axioms smooth_of_snc
#print axioms ambient_of_snc
end H4.LM.Corrected.Pencil.Deformation
