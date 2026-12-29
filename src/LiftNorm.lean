import ContractPrime

/-!
# Descent from K[X] to A[X], where K is the fraction field of A

An odd prime is obtained over A[X] unless the original multiplier can
become a unit of A by multiplication by a norm. For the vertical primes
one must verify the anisotropy of the binary residue.
-/
namespace Kap15.Subform
open Polynomial

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K]

theorem polynomial_clears : Clears (mapRingHom (algebraMap A K)) := by
  intro f
  obtain ⟨r,hr,h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) f
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors A) f,C r,?_,?_⟩
  · change IsUnit ((C r).map (algebraMap A K))
    rw [map_C, isUnit_C, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (nonZeroDivisors.ne_zero hr)
  · change Polynomial.map (algebraMap A K) _ = (C r).map (algebraMap A K) * f
    rw [h,map_C,← smul_eq_C_mul, IsScalarTower.algebraMap_smul]

theorem constant_descent {b d : A[X]} {c : K} (hc : c ≠ 0)
    (h : ToNorm (b.map (algebraMap A K)) (d.map (algebraMap A K)) (C c)) :
    ∃ l : A, l ≠ 0 ∧ ToNorm b d (C l) := by
  let i := algebraMap A K
  have hi := IsFractionRing.injective A K
  obtain ⟨u,v,hv,hu⟩ := IsFractionRing.div_surjective A c
  have hv₀ : v ≠ 0 := nonZeroDivisors.ne_zero hv
  have hv' : i v ≠ 0 := (map_ne_zero_iff _ hi).mpr hv₀
  have hu' : i u = c * i v := (div_eq_iff hv').mp hu
  have hu₀ : u ≠ 0 := fun hz => hc (by rw [← hu,hz,map_zero,zero_div])
  refine ⟨u*v,mul_ne_zero hu₀ hv₀,?_⟩
  have hj : Function.Injective (mapRingHom i) := map_injective i hi
  apply ToNorm.contract hj polynomial_clears
  apply h.trans
  refine ⟨0,C (i v),1,one_ne_zero,?_⟩
  change C c * _ = (Polynomial.map i (C (u*v))) * _
  rw [map_C,map_mul,hu',map_mul,map_mul]; ring

variable [UniqueFactorizationMonoid A]

theorem polynomial_norm_or_prime {b d : A[X]}
    (hb : (b.map (algebraMap A K)).natDegree ≤ 2)
    (hn : ∀ t r : K, r^2 + (b.map (algebraMap A K)).eval t ≠ 0)
    (hi : ∀ q : A, Prime q → InertAt (C q) b) (hd : d ≠ 0) :
    (∃ u : A, IsUnit u ∧ ToNorm b d (C u)) ∨
    ∃ p : A[X], Prime p ∧ InertAt p b ∧ OddAt p d := by
  let j := mapRingHom (algebraMap A K)
  have hj : Function.Injective j := map_injective _ (IsFractionRing.injective A K)
  have hd' := (map_ne_zero_iff _ hj).mpr hd
  rcases norm_or_prime hb hn hd' with ⟨c,hc,h⟩ | ⟨p,hp,hpi,hpo⟩
  · obtain ⟨l,hl,ht⟩ := constant_descent (A := A) (b := b) (d := d) hc h
    obtain ⟨s,e,hs,he,heq,hsf⟩ := extract_squares hl
    have he' : ToNorm b d (C e) := by
      apply ht.trans
      rw [heq,map_mul,map_pow]
      exact ToNorm.remove_square (by simpa using hs)
    by_cases hu : IsUnit e
    · exact Or.inl ⟨e,hu,he'⟩
    obtain ⟨q,hq,k,hk⟩ := WfDvdMonoid.exists_irreducible_factor hu he
    have hp : Prime (C q) := prime_C_iff.mpr hq.prime
    have hki : ¬C q ∣ C k := by
      intro hg
      have hqk := (C_dvd_iff_dvd_coeff q (C k)).mp hg 0
      rw [coeff_C_zero] at hqk
      obtain ⟨w,hw⟩ := hqk
      exact hsf q hq.prime ⟨w,by rw [hk,hw,sq,mul_assoc]⟩
    refine Or.inr ⟨C q,hp,hi q hq.prime,OddAt.pullback hp (hi q hq.prime) he' ?_⟩
    exact ⟨1,1,C k,one_ne_zero,one_ne_zero,hki,by rw [hk,map_mul]; ring⟩
  · exact Or.inr (Clears.contract_bad polynomial_clears hj hd hp hpi hpo)

end Kap15.Subform
