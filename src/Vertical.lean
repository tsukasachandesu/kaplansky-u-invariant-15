import LiftNorm

/-!
# Quadratic residues at vertical primes

If the constant term of a diagonal quadratic polynomial vanishes at
a coefficient prime, one needs the residue of the leading coefficient.
The first lemma supplies this check using a quadratic algebra.
-/

namespace Kap15.Subform
open Polynomial
variable {K : Type*} [Field K]

theorem quadratic_inert [NeZero (2 : K)] {D u : K}
    (hd : ∀ z : K, z^2 ≠ D) (hu : ∀ z : K, z^2 ≠ -u)
    (hdu : ∀ z : K, z^2 ≠ -u*D) : InertAt (X^2-C D) (C u) := by
  have hp : Prime (X^2-C D) :=
    (X_pow_sub_C_irreducible_of_prime Nat.prime_two hd).prime
  by_contra hi
  obtain ⟨r,_,q,hq⟩ := split_remainder hp hi
  let E := QuadraticAlgebra K D 0
  let w : E := QuadraticAlgebra.omega
  let j := algebraMap K E
  let f := eval₂RingHom j w
  have hw : w^2 = j D := by
    simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := D) (b := (0 : K)))
  have hc (c : K) : f (C c) = j c := eval₂_C _ _
  have hx : f X = w := eval₂_X _ _
  have hz : (f r)^2 = j (-u) := by
    have h := congrArg f hq
    rw [map_add,map_pow,map_mul,map_sub,map_pow,hc,hc,hx,hw,sub_self,zero_mul] at h
    rw [map_neg]; exact eq_neg_of_add_eq_zero_left h
  have hr := congrArg QuadraticAlgebra.re hz
  have ht := congrArg QuadraticAlgebra.im hz
  rw [sq] at hr ht
  change (f r).re * (f r).re + D * (f r).im * (f r).im = -u at hr
  change (f r).re * (f r).im + (f r).im * (f r).re + 0 * (f r).im * (f r).im = 0 at ht
  have h : 2 * ((f r).re * (f r).im) = 0 := by linear_combination ht
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (NeZero.ne (2 : K))) with ha | hb
  · apply hdu (D*(f r).im)
    rw [ha] at hr
    linear_combination D*hr
  · apply hu (f r).re
    simpa [hb,sq] using hr

theorem nonsquare_quadratic [NeZero (2 : K)] {u v : K} (hu : u ≠ 0)
    (hv : v = 0 → ∀ z : K, z^2 ≠ -u) (x y : K[X])
    (h : y^2 + (C u * X^2 + C v) * x^2 = 0) : x = 0 ∧ y = 0 := by
  have hx : x = 0 := by
    by_contra hx
    by_cases h₀ : v = 0
    · have he : y^2 = C (-u) * (X*x)^2 := by
        rw [h₀,map_zero,add_zero] at h
        rw [map_neg]; linear_combination h
      have hl := congrArg leadingCoeff he
      simp only [leadingCoeff_pow,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,one_mul] at hl
      apply hv h₀ (y.leadingCoeff / x.leadingCoeff)
      rw [div_pow,div_eq_iff (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hx))]
      exact hl
    · apply poly_not_sq_of_quad (neg_ne_zero.mpr h₀) (neg_ne_zero.mpr hu) (p := y) hx
      rw [map_neg,map_neg]; linear_combination h
  rw [hx] at h
  simp at h
  exact ⟨hx,h⟩

variable {A : Type} [CommRing A] {p u v : A}

/-- The field of fractions of the quotient, with the kernel and the
denominator property recorded. -/
theorem residue_field (hp : Prime p) :
    ∃ (L : Type) (_ : Field L) (j : A →+* L), (∀ z, j z = 0 ↔ p ∣ z) ∧ Clears j := by
  let I := Ideal.span ({p} : Set A)
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let R := A ⧸ I
  let L := FractionRing R
  let i := algebraMap R L
  let π := Ideal.Quotient.mk I
  refine ⟨L,inferInstance,i.comp π,?_,?_⟩
  · intro z
    change i (π z) = 0 ↔ p ∣ z
    rw [map_eq_zero_iff _ (IsFractionRing.injective R L)]
    exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  · intro x
    obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R x
    obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s,hs⟩ := Ideal.Quotient.mk_surjective b
    have hb₀ : i b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr
      (nonZeroDivisors.ne_zero hb)
    refine ⟨r,s,?_,?_⟩
    · change IsUnit (i (Ideal.Quotient.mk I s))
      rw [hs]; exact hb₀.isUnit
    · change i (Ideal.Quotient.mk I r) = i (Ideal.Quotient.mk I s) * x
      rw [hr,hs,mul_comm]; exact (div_eq_iff hb₀).mp he

theorem vertical_inert (hp : Prime p) (h₂ : ¬ p ∣ 2) (hu : ¬p ∣ u)
    (hv : p ∣ v → InertAt p u) : InertAt (C p) (C u * X^2 + C v) := by
  obtain ⟨L,inst,j,hj,hc⟩ := residue_field hp
  have : NeZero (2 : L) := ⟨fun h => h₂ ((hj _).mp (by rw [map_ofNat,h]))⟩
  have hu' : j u ≠ 0 := fun h => hu ((hj _).mp h)
  have hv' (h : j v = 0) (z : L) : z^2 ≠ -(j u) := by
    intro hz
    obtain ⟨a,b,hb,ha⟩ := hc z
    have he : p ∣ a^2+u*b^2 := (hj _).mp (by
      rw [map_add,map_mul,map_pow,map_pow,ha,mul_pow,hz]; ring)
    exact hb.ne_zero ((hj b).mpr (hv ((hj _).mp h) b a he).1)
  let f := mapRingHom j
  have hf (z : A[X]) : f z = 0 ↔ C p ∣ z := by
    rw [C_dvd_iff_dvd_coeff]
    change Polynomial.map j z = 0 ↔ _
    rw [Polynomial.ext_iff]
    simp only [coeff_map,coeff_zero,hj]
  intro x y h
  have he := (hf _).mpr h
  simp only [map_add,map_mul,map_pow] at he
  have hC (a : A) : f (C a) = C (j a) := map_C j
  have hX : f X = X := map_X j
  rw [hC,hC,hX] at he
  obtain ⟨hx,hy⟩ := nonsquare_quadratic hu' hv' _ _ he
  exact ⟨(hf _).mp hx,(hf _).mp hy⟩

end Kap15.Subform
