import H4TowerEightSupport

/-! # 開部分で消える素サイクルを主因子上へ移す
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

open scoped nonZeroDivisors
variable [IsNoetherianRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P : Witness F} {b : F →+* A}

theorem boundary (u : A) (hu : u ≠ 0)
    (h : Generates P ((Ideal.Quotient.mk (Ideal.span {u})).comp b))
    (N : AddSubgroup (CH (Spec (.of A)) 0))
    (good : ∀ x : Spec (.of A), Good P b x → prime 0 x ∈ N)
    (y : Spec (.of A)) (hm : u ∈ y.asIdeal) : prime 0 y ∈ N := by
  let I := Ideal.span {u}
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hI : I ≤ y.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  have hr : y ∈ Set.range j := by
    change y ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact hI
  obtain ⟨x,rfl⟩ := hr
  have hj (z : Spec (.of (A ⧸ I))) : closedPush j 0 (prime 0 z) = prime 0 (j z) :=
    closedPush_single _ _ _ _
  rw [← hj]
  refine h (N.comap (closedPush j 0)) ?_ ?_ x
  · intro z hz
    rw [AddSubgroup.mem_comap,hj]
    have nn : ¬ IsUnit u := fun e => (j x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm e)
    suffices prime 0 (j z) = 0 by rw [this]; exact N.zero_mem
    apply factorial_one
    rw [← idealHeight_eq_coheight]
    change (Ideal.comap (Ideal.Quotient.mk I) z.asIdeal).height = 1
    rw [hz,← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hu) nn
  · intro z hz
    rw [AddSubgroup.mem_comap,hj]
    apply good
    intro L _ f hf
    let s := Ideal.Quotient.lift I f
      (show I ≤ RingHom.ker f from le_trans (show I ≤ (j z).asIdeal from
        fun a ha => show Ideal.Quotient.mk I a ∈ z.asIdeal by
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Ideal.zero_mem _) hf)
    have hs : z.asIdeal ≤ RingHom.ker s := by
      intro a ha
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hf ha
    exact hz L s hs

theorem of_principal_open [Algebra F A] [Algebra.FiniteType F A]
    (u : A) (hu : u ≠ 0) (B : Type) [CommRing B] [Algebra A B]
    [IsLocalization.Away u B] (aff : PositiveZero (Spec (.of B)))
    (h : Generates P ((Ideal.Quotient.mk (Ideal.span {u})).comp b)) : Generates P b := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let S := Submonoid.powers u
  have : IsPreimmersion j := IsPreimmersion.of_isLocalization S
  have : Flat j := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S))
  let v := Spec.map (CommRingCat.ofHom (algebraMap F A))
  have : LocallyOfFiniteType v := by
    unfold v
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  intro N gen good y
  by_cases e : y = genericPoint (Spec (.of A))
  · exact gen _ (by rw [e,genericPoint_eq_bot_of_affine]; rfl)
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (Frame.finite_height _ y)
  have pos : 0 < d := by
    have hp := Order.coheight_pos_of_lt_top (strict_generic e)
    rw [← hd] at hp
    exact_mod_cast hp
  refine prime_mem_of_open j (graded_of_finiteType v) N ?_ (aff d pos) y hd.symm
  intro z _ he
  apply boundary u hu h N good z
  change z ∉ Set.range (PrimeSpectrum.comap (algebraMap A B)) at he
  rw [PrimeSpectrum.localization_comap_range B S] at he
  exact not_not.mp (fun hn => he ((Ideal.disjoint_powers_iff_notMem u z.isPrime.isRadical).mpr hn))

#print axioms boundary
#print axioms of_principal_open
end H4.Tower.Eight
end
