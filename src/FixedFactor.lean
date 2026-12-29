import Mathlib

/-! Factorial descent for a quadratic extension of the coefficient field. -/
namespace Kap15.FixedFactor
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    {f : R →+* S} {σ : S →+* S}

theorem contract_dvd (hi : Function.Injective f)
    (hf : ∀ x, σ x = x ↔ ∃ a, f a = x) (a b : R) :
    f a ∣ f b ↔ a ∣ b := by
  refine ⟨?_,fun h => map_dvd f h⟩
  rintro ⟨c,hc⟩
  by_cases h0 : f a = 0
  · have h : b = 0 := hi (by rw [hc,h0,zero_mul,map_zero])
    rw [h];exact dvd_zero _
  have hfix (x) : σ (f x) = f x := (hf _).mpr ⟨_,rfl⟩
  have hh := congrArg σ hc
  rw [map_mul,hfix,hfix,hc] at hh
  obtain ⟨d,rfl⟩ := (hf _).mp (mul_left_cancel₀ h0 hh.symm)
  exact ⟨d,hi (by rw [hc,map_mul])⟩

theorem orbit (hs : Function.Involutive σ)
    (hu : ∀ u : S, IsUnit u → u ≠ -1 → IsUnit (1+u))
    (ht : ∃ t : S, IsUnit t ∧ σ t = -t) {p : S} (hp : Prime p) :
    ∃ z : S, σ z = z ∧ z ≠ 0 ∧ p ∣ z ∧ ∀ y, σ y = y → p ∣ y → z ∣ y := by
  by_cases h : p ∣ σ p
  · obtain ⟨u,he⟩ := h
    have h1 := congrArg σ he
    rw [hs p,map_mul,he,mul_assoc] at h1
    have h2 : 1 = u * σ u := mul_left_cancel₀ hp.ne_zero (by rwa [mul_one])
    have h3 : IsUnit u := isUnit_of_dvd_one ⟨_,h2⟩
    by_cases h4 : u = -1
    · obtain ⟨t,htu,hts⟩ := ht
      refine ⟨p*t,?_,mul_ne_zero hp.ne_zero htu.ne_zero,dvd_mul_right _ _,?_⟩
      · rw [map_mul,he,h4,hts];ring
      intro y _ hy
      exact dvd_trans (by simpa using mul_dvd_mul_left p (show t ∣ (1:S) from htu.dvd)) hy
    have h5 := hu u h3 h4
    refine ⟨p*(1+u),?_,mul_ne_zero hp.ne_zero h5.ne_zero,dvd_mul_right _ _,?_⟩
    · rw [mul_add,mul_one,←he,map_add,hs p,add_comm]
    intro y _ hy
    exact dvd_trans (by simpa using mul_dvd_mul_left p (show 1+u ∣ (1:S) from h5.dvd)) hy
  have hn : σ p ≠ 0 := fun he => hp.ne_zero (hs.injective (by rw [he,map_zero]))
  refine ⟨p * σ p,by rw [map_mul,hs p,mul_comm],mul_ne_zero hp.ne_zero hn,dvd_mul_right _ _,?_⟩
  intro y hy hd
  have hh := map_dvd σ hd
  rw [hy] at hh
  obtain ⟨c,rfl⟩ := hh
  obtain ⟨d,rfl⟩ := (hp.dvd_or_dvd hd).resolve_left h
  exact ⟨d,by ring⟩

theorem downstairs (hi : Function.Injective f)
    (hf : ∀ x, σ x = x ↔ ∃ a, f a = x) (hs : Function.Involutive σ)
    (hu : ∀ u : S, IsUnit u → u ≠ -1 → IsUnit (1+u))
    (ht : ∃ t : S, IsUnit t ∧ σ t = -t) {p : S} (hp : Prime p) :
    ∃ a : R, Prime a ∧ ∀ y, p ∣ f y → a ∣ y := by
  obtain ⟨z,hz,h0,hd,hy⟩ := orbit hs hu ht hp
  obtain ⟨a,rfl⟩ := (hf _).mp hz
  have hm (y) (h : p ∣ f y) := (contract_dvd hi hf a y).mp
    (hy (f y) ((hf _).mpr ⟨y,rfl⟩) h)
  refine ⟨a,⟨fun h => h0 (by rw [h,map_zero]),?_,?_⟩,hm⟩
  · intro h
    exact hp.not_unit (isUnit_of_dvd_unit hd (h.map f))
  intro x y hx
  have h := dvd_trans hd (map_dvd f hx)
  rw [map_mul] at h
  exact (hp.dvd_or_dvd h).imp (hm x) (hm y)

theorem descent [IsNoetherianRing R] [UniqueFactorizationMonoid S]
    (hi : Function.Injective f) (hf : ∀ x, σ x = x ↔ ∃ a, f a = x)
    (hs : Function.Involutive σ)
    (hu : ∀ u : S, IsUnit u → u ≠ -1 → IsUnit (1+u))
    (ht : ∃ t : S, IsUnit t ∧ σ t = -t) :
    UniqueFactorizationMonoid R := by
  refine { irreducible_iff_prime := ?_ }
  intro x
  refine ⟨fun hx => ?_,Prime.irreducible⟩
  have hn : ¬IsUnit (f x) := by
    intro h
    apply hx.not_isUnit
    apply isUnit_of_dvd_one
    exact (contract_dvd hi hf _ _).mp (h.dvd)
  obtain ⟨p,hp,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn
    (show f x ≠ 0 from fun e => hx.ne_zero (hi (e.trans (map_zero f).symm)))
  obtain ⟨a,ha,h⟩ := downstairs hi hf hs hu ht hp.prime
  have he := ha.irreducible.associated_of_dvd hx (h x hd)
  exact he.prime ha

#print axioms descent
end Kap15.FixedFactor
