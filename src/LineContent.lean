import LineChart

/-!
# Common factors and specialization to a general line
-/

namespace Kap15.Section
open UniqueFactorizationMonoid
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

def GoodPrimes (f : R →+* S) : Prop :=
  ∀ q : S, Prime q → ∀ a : R, a ≠ 0 → q ∣ f a →
    ∃ p : R, Prime p ∧ ∀ x, q ∣ f x ↔ p ∣ x

section Normalize
variable [NormalizedGCDMonoid R] [NormalizedGCDMonoid S]
variable {ι : Type} (s : Finset ι) (v : ι → R)

omit [IsDomain R] in
theorem content_dvd {a b : R} (h : ∀ i ∈ s, a ∣ b * v i) : a ∣ b * s.gcd v :=
  (Finset.dvd_gcd h).trans (s.gcd_mul_left' v b).dvd

omit [IsDomain R] in
theorem GoodPrimes.content [UniqueFactorizationMonoid S] {f : R →+* S}
    (hf : GoodPrimes f) (hi : Function.Injective f) (hv : ∃ i ∈ s, v i ≠ 0) :
    Associated (s.gcd fun i => f (v i)) (f (s.gcd v)) := by
  classical
  obtain ⟨i,hi',hvi⟩ := hv
  obtain ⟨u,hu,he⟩ := Finset.extract_gcd v (show s.Nonempty from ⟨i,hi'⟩)
  have hui : u i ≠ 0 := fun h => hvi (by rw [hu i hi',h,mul_zero])
  have hunit : IsUnit (s.gcd fun j => f (u j)) := by
    have hn : (s.gcd fun j => f (u j)) ≠ 0 := fun h =>
      hui (hi ((Finset.gcd_eq_zero_iff.mp h i hi').trans (map_zero f).symm))
    by_contra h
    obtain ⟨q,hq,hd⟩ := WfDvdMonoid.exists_irreducible_factor h hn
    have hq' (j) (hj : j ∈ s) : q ∣ f (u j) := hd.trans (Finset.gcd_dvd hj)
    obtain ⟨p,hp,hp'⟩ := hf q (irreducible_iff_prime.mp hq) _ hui (hq' i hi')
    have hx : p ∣ s.gcd u := Finset.dvd_gcd fun j hj => (hp' _).mp (hq' _ hj)
    exact hp.not_isUnit (isUnit_of_dvd_one (he ▸ hx))
  rw [show (s.gcd fun i => f (v i)) = s.gcd (fun i => f (s.gcd v) * f (u i)) from
    Finset.gcd_congr rfl (fun j hj => by rw [hu j hj,map_mul])]
  refine (s.gcd_mul_left' (fun i => f (u i)) _).trans ?_
  simpa only [mul_one] using ((associated_one_iff_isUnit.mpr hunit).mul_left (f (s.gcd v)))

end Normalize

theorem avoid [NormalizationMonoid R] [UniqueFactorizationMonoid R]
    {p : R} (hp : p ≠ 0) (I : Ideal R) (hpi : p ∈ I)
    (h : ∀ q : R, Prime q → ∃ r ∈ I, ¬q ∣ r) :
    ∃ q ∈ I, q ≠ 0 ∧ IsRelPrime p q := by
  classical
  by_cases u : IsUnit p
  · exact ⟨p,hpi,hp,fun _ hx _ => isUnit_of_dvd_unit hx u⟩
  let s := (normalizedFactors p).toFinset
  let J := fun q : R => Ideal.span {q}
  have hs (q) (hq : q ∈ s) : Prime q := prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hq)
  have hj (q) (hq : q ∈ s) : (J q).IsPrime :=
    (Ideal.span_singleton_prime (hs q hq).ne_zero).mpr (hs q hq)
  have hh : ¬ ((I : Set R) ⊆ ⋃ i ∈ (↑s : Set R), (J i : Set R)) := by
    intro hh
    obtain ⟨i,hi,hle⟩ := (Ideal.subset_union_prime (s := s) (f := J) p p
      (fun i hi _ _ => hj i hi)).mp hh
    obtain ⟨r,hr,hnd⟩ := h _ (hs i hi)
    exact hnd (Ideal.mem_span_singleton.mp (hle hr))
  obtain ⟨q,hq,hq'⟩ := Set.not_subset.mp hh
  have hr : IsRelPrime p q := by
    refine (isRelPrime_iff_no_prime_factors hp).mpr ?_
    intro d hdp hdq hd
    obtain ⟨z,hz,ha⟩ := exists_mem_normalizedFactors_of_dvd hp hd.irreducible hdp
    exact hq' (Set.mem_iUnion₂.mpr ⟨z,Multiset.mem_toFinset.mpr hz,
      Ideal.mem_span_singleton.mpr (ha.symm.dvd.trans hdq)⟩)
  exact ⟨q,hq,fun h0 => u (hr (dvd_refl p) (by rw [h0]; exact dvd_zero _)),hr⟩

end Kap15.Section

namespace Kap15.Line
open Polynomial
variable {F E : Type} [Field F] [Field E] [Algebra F E]
    {b : Fin 16 → F} {x y : Fin 15 → E}

set_option maxHeartbeats 1100000 in
theorem good [NeZero (2 : E)] (hb : Aniso b) (h : OnLine b x y) :
    Section.GoodPrimes (restrict F (front x) (front y)) := by
  intro q hq a ha hd
  let : Fact (Irreducible q) := ⟨hq.irreducible⟩
  let K := AdjoinRoot q
  let f := IsScalarTower.toAlgHom F E K
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) (algebraMap E K).injective
  let j := AdjoinRoot.mk q
  have hj (v : E) : j (C v) = f v := AdjoinRoot.mk_C v
  let z := front (pt (f ∘ x) (f ∘ y) (j X))
  have he (p : Poly14 F) : q ∣ restrict F (front x) (front y) p ↔ MvPolynomial.aeval z p = 0 := by
    rw [←AdjoinRoot.mk_eq_zero,map_restrict f j hj x y]
  have hr : 13 ≤ rk F (Set.range z) := (h.map f).finite (diag_ne hb) (const_ne hb) (j X)
  obtain ⟨p,hp,hz⟩  := prime_in_kernel (MvPolynomial.aeval (R := F) z).toRingHom ha ((he _).mp hd)
  exact ⟨p,hp,fun r => ⟨fun hu => kernel_dvd hr hp hz ((he _).mp hu),
    fun hu => ((he _).mpr hz).trans (map_dvd (restrict F (front x) (front y)) hu)⟩⟩

end Kap15.Line
#print axioms Kap15.Section.GoodPrimes.content
#print axioms Kap15.Section.avoid
#print axioms Kap15.Line.good
