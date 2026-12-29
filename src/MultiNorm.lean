import DiagonalResidue

/-!
# An odd prime in the original multivariate polynomial ring

The constant in the one-variable statement belongs to a coefficient
field of rational functions. Vertical primes and the description of
units in a polynomial ring reduce it to a constant in the ground field.
-/

namespace Kap15.Subform
open MvPolynomial
variable {F : Type} [Field F] {m : ℕ}

theorem OddAt.equiv {A B : Type*} [CommRing A] [CommRing B] {p d : A}
    (he : OddAt p d) (e : A ≃+* B) : OddAt (e p) (e d) := by
  obtain ⟨s,t,k,hs,ht,hk,h⟩ := he
  refine ⟨e s,e t,e k,(map_ne_zero_iff _ e.injective).mpr hs,
    (map_ne_zero_iff _ e.injective).mpr ht,fun h => hk ((map_dvd_iff e).mp h),?_⟩
  simpa only [map_pow,map_mul] using congrArg e h

theorem InertAt.equiv {A B : Type*} [CommRing A] [CommRing B] {p b : A}
    (hi : InertAt p b) (e : A ≃+* B) : InertAt (e p) (e b) := by
  apply inert_contract (q := p) e.symm.toRingHom
  · intro z
    obtain ⟨x,rfl⟩ := e.surjective z
    change p ∣ e.symm (e x) ↔ _
    rw [e.symm_apply_apply,map_dvd_iff]
  · change InertAt p (e.symm (e b))
    rw [e.symm_apply_apply]; exact hi

theorem norm_or_prime_mv [Infinite F] [NeZero (2 : F)]
    {b : Fin (m+3) → F} {c : F} (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0)
    (hu : ∀ z : Rat F (m+1), z^2 ≠ -algebraMap F (Rat F (m+1)) (b 0))
    (hn : ∀ t r : Rat F (m+2), r^2 + (view F (m+2) (gen b c)).eval t ≠ 0)
    {d : Poly F (m+3)} (hd : d ≠ 0) :
    (∃ k : F, k ≠ 0 ∧ ToNorm (gen b c) d (C k)) ∨
    ∃ p : Poly F (m+3), Prime p ∧ InertAt p (gen b c) ∧ OddAt p d := by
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
  have hd' := (map_ne_zero_iff _ e.injective).mpr hd
  rcases polynomial_norm_or_prime (A := A) (K := K) (b := e f) (d := e d) hf hn hv hd' with
    ⟨u,hu',h⟩ | ⟨q,hq,hi,ho⟩
  · obtain ⟨k,hk,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu'
    refine Or.inl ⟨k,hk.ne_zero,?_⟩
    have he : e (C k) = Polynomial.C (C k) := by
      change finSuccEquiv F (m+2) (C k) = _
      rw [finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
    rw [← he] at h
    have h' : ToNorm (e.symm (e f)) (e.symm (e d)) (e.symm (e (C k))) :=
      h.map e.symm.toRingHom e.symm.injective
    simpa only [RingEquiv.symm_apply_apply] using h'
  · refine Or.inr ⟨e.symm q,(MulEquiv.prime_iff e.symm).mpr hq,?_,?_⟩
    · simpa only [RingEquiv.symm_apply_apply] using hi.equiv e.symm
    · simpa only [RingEquiv.symm_apply_apply] using ho.equiv e.symm

end Kap15.Subform
