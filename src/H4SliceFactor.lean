import H4CoordinateCuts
import QuadraticFactor

/-! The affine slice is a retract of the localized cone. This lets us
reuse the factorization proof of Kap15.Moving.Cone on the actual chart. -/
noncomputable section
namespace Kap15.H4Coordinates
open QuadricCycle.Chart
set_option maxHeartbeats 450000

private theorem prime_above {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] (r : B →+* A) (b : B)
    (h : r b ≠ 0) (hu : ¬ IsUnit (r b)) : ∃ p, Prime p ∧ p ∣ b ∧ ¬ IsUnit (r p) := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h (map_zero _)).elim
  | h₂ a ha => exact (hu (ha.map _)).elim
  | h₃ a p _ hp ih =>
    by_cases e : IsUnit (r p)
    · rw [map_mul] at h hu
      obtain ⟨q,hq,hd,hnu⟩ := ih (right_ne_zero_of_mul h) (fun ha => hu (e.mul ha))
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hnu⟩
    · exact ⟨p,hp,dvd_mul_right p a,e⟩

theorem factorial_retract {A B : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    (i : A →+* B) (r : B →+* A) (e : Function.LeftInverse r i) :
    UniqueFactorizationMonoid A where
  irreducible_iff_prime := by
    refine ⟨fun h => ?_, Prime.irreducible⟩
    rename_i a
    obtain ⟨p,hp,hd,hu⟩ := prime_above r (i a) (by rw [e]; exact h.ne_zero)
      (by rw [e]; exact h.not_isUnit)
    have ha : r p ∣ a := (e a) ▸ (map_dvd r hd)
    have h' := (h.dvd_iff.mp ha).resolve_left hu
    have down {z : A} (hz : p ∣ i z) : a ∣ z := by
      have := map_dvd r hz
      rw [e] at this
      exact h'.dvd.trans this
    refine ⟨h.ne_zero,h.not_isUnit,fun x y hxy => ?_⟩
    have hmul := hd.trans (map_dvd i hxy)
    rw [map_mul] at hmul
    exact (hp.dvd_or_dvd hmul).imp down down

variable {F : Type} [Field F] [CharZero F] {m : ℕ} (a : Fin (m+5) → F)

theorem cone_factorial (ha : ∀ i, a i ≠ 0) : UniqueFactorizationMonoid (Cone a) := by
  have he : eqn a = Moving.Cone.quad a := by
    simp only [eqn,Moving.Cone.quad,Moving.diagonal,QuadraticMap.weightedSumSquares_apply,
      smul_eq_mul,MvPolynomial.algebraMap_eq,pow_two]
  unfold Cone equationIdeal
  rw [he]
  have := (Moving.Cone.root_universal a).domain (Moving.Cone.rootD a)
    (by rw [Fintype.card_fin]; omega) ha
  exact (Moving.Cone.root_universal a).factorial (Moving.Cone.rootD a)
    (n := m+3) (by omega) ha

theorem linear_slice (ha : ∀ i, a i ≠ 0) (l : Fin (m+5) → F) (hx : lin a l ≠ 0) :
    IsDomain (RingOf a l) ∧ UniqueFactorizationMonoid (RingOf a l) := by
  have := chart_field a ha
  have := coneDomain a ha
  have := cone_factorial a ha
  have : IsDomain (Loc a l) := Localization.Away.isDomain hx
  have : UniqueFactorizationMonoid (Loc a l) :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (lin a l)) _
  let j := (algebraMap (Patch a l) (Loc a l)).comp
    (dehomEquiv a l).symm.toRingHom
  let r := IsLocalization.Away.lift (S := Loc a l) (lin a l)
    (g := restrict a l) (by rw [restrict_lin]; exact isUnit_one)
  have he : Function.LeftInverse r j := fun x => (dehomEquiv a l).apply_symm_apply x
  have := he.injective.isDomain j
  exact ⟨this,factorial_retract j r he⟩

theorem slice_factorial (ha : ∀ i, a i ≠ 0) :
    UniqueFactorizationMonoid (RingOf a lastForm) := by
  have := chart_field a ha
  have := affineDomain a ha
  have hx : lin a lastForm ≠ 0 := by
    intro h
    have e := restrict_lin a lastForm
    rw [h,map_zero] at e
    exact zero_ne_one e
  exact (linear_slice a ha _ hx).2

#print axioms cone_factorial
#print axioms slice_factorial
end Kap15.H4Coordinates
end
