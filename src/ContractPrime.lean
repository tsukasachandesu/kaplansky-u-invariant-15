import UnivariateNorm

/-!
# Contracting a prime from a localization

We use an injective map j for which denominators can be cleared by
elements whose images are units. Contraction of a prime element is
principal over a factorial domain. The binary residue and the parity
condition both descend to the original ring.
-/

namespace Kap15.Subform

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Clearing a denominator without an extra choice of a submonoid. -/
def Clears (j : R →+* S) : Prop :=
  ∀ x : S, ∃ a b : R, IsUnit (j b) ∧ j a = j b * x

variable {j : R →+* S} {b d e : R}

theorem ToNorm.contract [IsDomain S] (hj : Function.Injective j) (hc : Clears j)
    (h : ToNorm (j b) (j d) (j e)) : ToNorm b d e := by
  obtain ⟨x,y,m,hm,h⟩ := h
  obtain ⟨a,r,hr,ha⟩ := hc x
  obtain ⟨c,s,hs,hc'⟩ := hc y
  obtain ⟨u,t,ht,hu⟩ := hc m
  refine ⟨a*s*t,c*r*t,u*r*s,?_,?_⟩
  · intro hz
    have hu₀ : j u ≠ 0 := hu.symm ▸ mul_ne_zero ht.ne_zero hm
    apply mul_ne_zero (mul_ne_zero hu₀ hr.ne_zero) hs.ne_zero
    rw [← map_mul, ← map_mul,hz,map_zero]
  · apply hj
    simp only [map_mul,map_add,map_pow,ha,hc',hu]
    linear_combination (j r * j s * j t)^2*h

theorem prime_not_dvd_unit {p t : S} (hp : Prime p) (ht : IsUnit t) : ¬ p ∣ t :=
  fun h => hp.not_isUnit (isUnit_of_dvd_unit h ht)

section
variable [WfDvdMonoid R]

/-- Remove squares from a nonzero element by well-foundedness. -/
theorem extract_squares (hd : d ≠ 0) :
    ∃ s e : R, s ≠ 0 ∧ e ≠ 0 ∧ d = s^2 * e ∧ ∀ q : R, Prime q → ¬q^2 ∣ e := by
  let T : Set R := {e | ∃ s, d = s^2 * e}
  have hn : T.Nonempty := ⟨d,1,by simp⟩
  obtain ⟨e,⟨s,he⟩,hmin⟩ := wellFounded_dvdNotUnit.has_min T hn
  have he₀ : e ≠ 0 := by intro hz; exact hd (by rw [he,hz,mul_zero])
  have hs : s ≠ 0 := by intro hz; exact hd (by rw [he,hz]; ring)
  refine ⟨s,e,hs,he₀,he,?_⟩
  rintro q hq ⟨l,hl⟩
  have hl₀ : l ≠ 0 := by intro hz; exact he₀ (by rw [hl,hz,mul_zero])
  apply hmin l ⟨s*q,by rw [he,hl,mul_pow,mul_assoc]⟩
  exact ⟨hl₀,q^2,fun h => hq.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self q (by decide)) h),
    hl.trans (mul_comm _ _)⟩

end

variable [UniqueFactorizationMonoid R] [IsDomain S] {p : S}

/-- A generator of the contraction of (p). -/
theorem Clears.prime_below (hc : Clears j) (hj : Function.Injective j) (hp : Prime p) :
    ∃ q : R, Prime q ∧ ∀ z, p ∣ j z ↔ q ∣ z := by
  let T : Set R := {z | z ≠ 0 ∧ p ∣ j z}
  obtain ⟨a,b,hb,ha⟩ := hc p
  have ha₀ : a ≠ 0 := by
    intro hz
    exact mul_ne_zero hb.ne_zero hp.ne_zero (by rw [← ha,hz,map_zero])
  have hn : T.Nonempty := ⟨a,ha₀,by rw [ha]; exact dvd_mul_left _ _⟩
  obtain ⟨q,⟨hq₀,hpq⟩,hmin⟩ := wellFounded_dvdNotUnit.has_min T hn
  have hq : Prime q := by
    apply Irreducible.prime
    refine ⟨fun h => prime_not_dvd_unit hp (h.map j) hpq,?_⟩
    intro u v huv
    have hu₀ : u ≠ 0 := by intro hz; exact hq₀ (by rw [huv,hz,zero_mul])
    have hv₀ : v ≠ 0 := by intro hz; exact hq₀ (by rw [huv,hz,mul_zero])
    rw [huv,map_mul] at hpq
    rcases hp.dvd_or_dvd hpq with hu | hv
    · exact Or.inr (Classical.byContradiction fun h => hmin u ⟨hu₀,hu⟩ ⟨hu₀,v,h,huv⟩)
    · exact Or.inl (Classical.byContradiction fun h =>
        hmin v ⟨hv₀,hv⟩ ⟨hv₀,u,h,huv.trans (mul_comm _ _)⟩)
  refine ⟨q,hq,fun z => ⟨?_,fun h => hpq.trans (map_dvd j h)⟩⟩
  rintro ⟨g,hg⟩
  obtain ⟨f,hf⟩ := hpq
  obtain ⟨u,v,hv,hu⟩ := hc f
  obtain ⟨r,s,hs,hr⟩ := hc g
  have hqu : ¬q ∣ u := by
    rintro ⟨w,hw⟩
    have hf₀ : f ≠ 0 := by
      intro hz
      exact hq₀ (hj (by rw [hf,hz,mul_zero,map_zero]))
    apply prime_not_dvd_unit hp hv
    refine ⟨j w,mul_right_cancel₀ hf₀ ?_⟩
    rw [← hu,hw,map_mul,hf]; ring
  have hqs : ¬q ∣ s := fun h => prime_not_dvd_unit hp hs
    ((show p ∣ j q from ⟨f,hf⟩).trans (map_dvd j h))
  have he : z*u*s = q*r*v := by
    apply hj
    simp only [map_mul,hg,hf,hu,hr]; ring
  have h : q ∣ z*u*s := ⟨r*v,by rw [he,mul_assoc]⟩
  exact (hq.dvd_or_dvd ((hq.dvd_or_dvd h).resolve_right hqs)).resolve_right hqu

variable [IsDomain R] [WfDvdMonoid S]

theorem Clears.contract_bad (hc : Clears j) (hj : Function.Injective j)
    (hd : d ≠ 0) (hp : Prime p) (hi : InertAt p (j b)) (ho : OddAt p (j d)) :
    ∃ q : R, Prime q ∧ InertAt q b ∧ OddAt q d := by
  obtain ⟨q,hq,hc'⟩ := hc.prime_below hj hp
  have hq' : InertAt q b := by
    intro x y h
    have hx := (hc' _).mpr h
    rw [map_add,map_mul,map_pow,map_pow] at hx
    obtain ⟨hx,hy⟩ := hi _ _ hx
    exact ⟨(hc' _).mp hx,(hc' _).mp hy⟩
  obtain ⟨s,e,hs,_,he,hsf⟩ := extract_squares hd
  have he' : OddAt p (j e) := by
    obtain ⟨l,t,k,hl,ht,hk,h⟩ := ho
    refine ⟨l*j s,t,k,mul_ne_zero hl ((map_ne_zero_iff _ hj).mpr hs),ht,hk,?_⟩
    rw [he,map_mul,map_pow] at h
    rw [mul_pow,mul_assoc]; exact h
  have hqe := (hc' e).mp (odd_dvd hp hi he' 1 one_ne_zero 0 1 (z := j e) (by ring))
  obtain ⟨k,hk⟩ := hqe
  have hqk : ¬ q ∣ k := by
    rintro ⟨l,hl⟩
    exact hsf q hq ⟨l,by rw [hk,hl,sq,mul_assoc]⟩
  exact ⟨q,hq,hq',1,s,k,one_ne_zero,hs,hqk,by rw [he,hk]; ring⟩

end Kap15.Subform
