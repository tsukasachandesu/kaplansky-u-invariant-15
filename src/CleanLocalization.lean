import BinaryRep
import PencilPivot
import ContractPrime

/-!
# Removing vertical common factors

A presentation over a localization can be cleared with one denominator.
If all vertical primes have anisotropic binary residue, cancellation in
the base ring leaves a presentation with no common prime.
-/

namespace Kap15.Subform
variable {R S : Type} [CommRing R] [CommRing S] {j : R →+* S} {n : ℕ}
variable {b : R} {a U V : Fin n → R}

theorem Clears.family (hc : Clears j) (u : Fin n → S) :
    ∃ (t : R) (v : Fin n → R), IsUnit (j t) ∧ ∀ i, j (v i) = j t * u i := by
  classical
  choose w c hunit he using fun i => hc (u i)
  refine ⟨∏ i, c i,fun i => (∏ k ∈ Finset.univ.erase i, c k) * w i,?_,?_⟩
  · rw [map_prod]
    exact IsUnit.prod_univ_iff.mpr hunit
  · intro i
    rw [map_mul,he,←mul_assoc,←map_mul,Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

theorem Clean.scale (h : Clean b U V) {c : R} (hc : IsUnit c) :
    Clean b (fun i => c * U i) (fun i => c * V i) := by
  intro p hp
  obtain ⟨i,k,hik⟩ := h p hp
  refine ⟨i,k,?_⟩
  rw [show mixed b (fun i => c * U i) (fun i => c * V i) i k =
    c^2 * mixed b U V i k by unfold mixed;ring]
  intro he
  exact hik ((hp.dvd_or_dvd he).resolve_left (prime_not_dvd_unit hp (hc.pow 2)))

theorem Clean.unscale {c : R} (h : Clean b (fun i => c * U i) (fun i => c * V i)) :
    Clean b U V := by
  intro p hp
  obtain ⟨i,k,hik⟩ := h p hp
  refine ⟨i,k,fun he => hik ?_⟩
  rw [show mixed b (fun i => c * U i) (fun i => c * V i) i k =
    c^2 * mixed b U V i k by unfold mixed;ring]
  exact dvd_mul_of_dvd_right he _

theorem lift_clean (hj : Function.Injective j) (hc : Clears j) {u v : Fin n → S}
    [IsDomain S] (h : BinaryRep (fun i => j (a i)) (j b) u v) (hh : Clean (j b) u v) :
    ∃ U V : Fin n → R, BinaryRep a b U V ∧ Clean (j b) (fun i => j (U i)) (fun i => j (V i)) := by
  obtain ⟨t,w,ht,hw⟩ := hc.family u
  obtain ⟨s,z,hs,hz⟩ := hc.family v
  have he : (fun i => j (s * w i)) = fun i => j (s*t) * u i := by
    funext i;rw [map_mul,hw,map_mul,mul_assoc]
  have he' : (fun i => j (t * z i)) = fun i => j (s*t) * v i := by
    funext i;rw [map_mul,hz,map_mul,mul_comm (j s) (j t),mul_assoc]
  have hunit : IsUnit (j (s*t)) := by rw [map_mul];exact hs.mul ht
  refine ⟨fun i => s * w i,fun i => t * z i,BinaryRep.of_map j hj ?_,?_⟩
  · rw [he,he']
    exact h.scale _ hunit.ne_zero
  · rw [he,he']
    exact hh.scale hunit

variable [IsDomain R] [WfDvdMonoid R] [UniqueFactorizationMonoid S]

theorem clean_vertical (hj : Function.Injective j)
    (hi : ∀ p : R, Prime p → IsUnit (j p) → InertAt p b)
    (h : BinaryRep a b U V) (hc : Clean (j b) (fun i => j (U i)) (fun i => j (V i))) :
    ∃ u v, BinaryRep a b u v ∧ Clean b u v := by
  classical
  let T : Set R := {d | ∃ u v, BinaryRep a b u v ∧
    Clean (j b) (fun i => j (u i)) (fun i => j (v i)) ∧ Q a v = d}
  have ht : T.Nonempty := ⟨_,U,V,h,hc,rfl⟩
  obtain ⟨_,⟨u,v,hg,hh,rfl⟩,hmin⟩ := wellFounded_dvdNotUnit.has_min T ht
  refine ⟨u,v,hg,?_⟩
  intro p hp
  by_contra! hd
  have hu : IsUnit (j p) := by
    by_contra hn
    obtain ⟨q,hq,hqp⟩ := WfDvdMonoid.exists_irreducible_factor hn
      ((map_ne_zero_iff _ hj).mpr hp.ne_zero)
    obtain ⟨i,k,hik⟩ := hh q hq.prime
    apply hik
    simpa only [mixed,map_add,map_mul] using hqp.trans (map_dvd j (hd i k))
  have hv (i) : p ∣ v i ∧ p ∣ u i := by
    apply hi p hp hu
    simpa only [mixed,pow_two,mul_assoc] using hd i i
  choose w hw using fun i => (hv i).2
  choose z hz using fun i => (hv i).1
  rw [funext hw,funext hz] at hg hh
  have hwz := hg.unscale hp.ne_zero
  have hh' : Clean (j b) (fun i => j (w i)) (fun i => j (z i)) := by
    simp only [map_mul] at hh
    exact hh.unscale
  apply hmin _ ⟨w,z,hwz,hh',rfl⟩
  refine ⟨hwz.nz,p^2,?_,?_⟩
  · exact fun hunit => hp.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) hunit)
  · rw [funext hz,Qmul,mul_comm]

end Kap15.Subform
