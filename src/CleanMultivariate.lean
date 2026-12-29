import CleanConic
import CleanLocalization
import MultiNorm

/-!
# Common-divisor-free representations over the full polynomial ring

Localize in all but one variable to apply conic descent. The remaining
primes divide constants in that variable. The binary residue argument
excludes a vertical common zero after clearing denominators primitively.
-/

namespace Kap15.Subform
open Polynomial
variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [UniqueFactorizationMonoid A] {n : ℕ}

theorem clean_polynomial {a U V : Fin n → A[X]} {b : A[X]}
    (hb : (b.map (algebraMap A K)).natDegree ≤ 2)
    (hn : ∀ t r : K, r^2 + (b.map (algebraMap A K)).eval t ≠ 0)
    (hi : ∀ q : A, Prime q → InertAt (C q) b) (h : BinaryRep a b U V) :
    ∃ u v, BinaryRep a b u v ∧ Clean b u v := by
  let j := mapRingHom (algebraMap A K)
  have hj : Function.Injective j := map_injective _ (IsFractionRing.injective A K)
  obtain ⟨u,v,hu,hh⟩ := clean_conic hb hn (h.map j hj)
  obtain ⟨w,z,hw,hz⟩ := lift_clean hj polynomial_clears hu hh
  refine clean_vertical hj ?_ hw hz
  intro p hp hunit
  have he : p.natDegree = 0 :=
    (natDegree_map_eq_of_injective (IsFractionRing.injective A K) p).symm.trans
      (natDegree_eq_zero_of_isUnit hunit)
  rw [eq_C_of_natDegree_eq_zero he] at hp ⊢
  exact hi _ (prime_C_iff.mp hp)

theorem Clean.equiv {R S : Type} [CommRing R] [CommRing S] {c : R} {u v : Fin n → R}
    (hc : Clean c u v) (e : R ≃+* S) :
    Clean (e c) (fun i => e (u i)) (fun i => e (v i)) := by
  intro p hp
  obtain ⟨i,j,hij⟩ := hc (e.symm p) ((MulEquiv.prime_iff e.symm).mpr hp)
  refine ⟨i,j,fun h => hij ?_⟩
  simpa only [mixed,map_add,map_mul,RingEquiv.symm_apply_apply] using map_dvd e.symm h

end Kap15.Subform

namespace Kap15.Subform
open MvPolynomial
variable {F : Type} [Field F] {m n : ℕ}

theorem clean_mv [Infinite F] [NeZero (2 : F)]
    {b : Fin (m+3) → F} {c : F} (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0)
    (hu : ∀ z : Rat F (m+1), z^2 ≠ -algebraMap F (Rat F (m+1)) (b 0))
    (hn : ∀ t r : Rat F (m+2), r^2 + (view F (m+2) (gen b c)).eval t ≠ 0)
    {a U V : Fin n → Poly F (m+3)} (h : BinaryRep a (gen b c) U V) :
    ∃ u v, BinaryRep a (gen b c) u v ∧ Clean (gen b c) u v := by
  let A := Poly F (m+2)
  let K := Rat F (m+2)
  let e := (finSuccEquiv F (m+2)).toRingEquiv
  let f := gen b c
  have hf : (view F (m+2) f).natDegree ≤ 2 := by
    rw [view_gen]
    exact Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  have hv (q : A) (hq : Prime q) : InertAt (Polynomial.C q) (e f) := by
    have htwo : IsUnit (2 : A) := by
      simpa only [map_ofNat] using (NeZero.ne (2 : F)).isUnit.map (C : F →+* A)
    rw [show e f = _ from succ_gen b c]
    exact vertical_inert hq (prime_not_dvd_unit hq htwo)
      (prime_not_dvd_unit hq ((hb 0).isUnit.map C))
      (fun h => gen_prime_inert (fun i => hb i.succ) hc (hb 0) hu hq h)
  obtain ⟨u,v,hh,ht⟩ := clean_polynomial (A := A) (K := K) (b := e f) hf hn hv
    (h.map e.toRingHom e.injective)
  refine ⟨fun i => e.symm (u i),fun i => e.symm (v i),?_,?_⟩
  · have h' := hh.map e.symm.toRingHom e.symm.injective
    change BinaryRep (fun i => e.symm (e (a i))) (e.symm (e f))
      (fun i => e.symm (u i)) (fun i => e.symm (v i)) at h'
    simpa only [RingEquiv.symm_apply_apply] using h'
  · simpa only [RingEquiv.symm_apply_apply] using ht.equiv e.symm

end Kap15.Subform
