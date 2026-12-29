import IndexTower

/-!
# Generic polynomial paths through a hypersurface

The translation Xᵢ ↦ Xᵢ + hᵢ(T) is an automorphism after adjoining T.
A prime that acquires positive degree in T therefore produces a field
of exactly that extension degree over the original rational function field.
-/

namespace Kap15.Translate
open Polynomial
variable {F σ : Type} [Field F]

noncomputable def path (h : σ → F[X]) : MvPolynomial σ F →+* (MvPolynomial σ F)[X] :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun i => C (MvPolynomial.X i) + (h i).map MvPolynomial.C)

theorem path_C (h : σ → F[X]) (a : F) : path h (MvPolynomial.C a) = C (MvPolynomial.C a) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem path_X (h : σ → F[X]) (i : σ) :
    path h (MvPolynomial.X i) = C (MvPolynomial.X i) + (h i).map MvPolynomial.C :=
  by simp [path]

noncomputable def shift (h : σ → F[X]) : (MvPolynomial σ F)[X] →+* (MvPolynomial σ F)[X] :=
  eval₂RingHom (path h) X

theorem shift_C (h : σ → F[X]) (z : MvPolynomial σ F) : shift h (C z) = path h z := by
  change eval₂ (path h) X (C z) = _
  rw [eval₂_C]

theorem shift_X (h : σ → F[X]) : shift h X = X := by
  change eval₂ (path h) X X = _
  rw [eval₂_X]

theorem shift_map (h : σ → F[X]) (f : F[X]) :
    shift h (f.map MvPolynomial.C) = f.map MvPolynomial.C := by
  have hh : (shift h).comp (mapRingHom MvPolynomial.C) = mapRingHom MvPolynomial.C := by
    apply Polynomial.ringHom_ext
    · intro r
      change shift h ((C r).map MvPolynomial.C) = (C r).map MvPolynomial.C
      rw [map_C, shift_C, path_C]
    · change shift h ((X : F[X]).map MvPolynomial.C) = X.map MvPolynomial.C
      rw [map_X, shift_X]
  exact DFunLike.congr_fun hh f

theorem shift_comp (h : σ → F[X]) :
    (shift (-h)).comp (shift h) = RingHom.id _ := by
  have hh : (shift (-h)).comp (path h) = C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, path_C, shift_C, path_C]
    · intro i
      rw [RingHom.comp_apply, path_X, map_add, shift_C, path_X, shift_map]
      simp
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, shift_C]
    exact DFunLike.congr_fun hh a
  · rw [RingHom.comp_apply, shift_X, shift_X]; rfl

noncomputable def shiftEquiv (h : σ → F[X]) :
    (MvPolynomial σ F)[X] ≃+* (MvPolynomial σ F)[X] :=
  RingEquiv.ofRingHom (shift h) (shift (-h))
    (by simpa only [neg_neg] using shift_comp (-h)) (shift_comp h)

theorem path_prime (h : σ → F[X]) {p : MvPolynomial σ F} (hp : Prime p) : Prime (path h p) := by
  rw [← shift_C]
  exact (MulEquiv.prime_iff (shiftEquiv h)).mpr (Polynomial.prime_C_iff.mpr hp)

theorem path_dvd_iff (h : σ → F[X]) (p z : MvPolynomial σ F) :
    path h p ∣ path h z ↔ p ∣ z := by
  refine ⟨fun hd => ?_, map_dvd (path h)⟩
  rw [← shift_C, ← shift_C h z] at hd
  have hh := map_dvd (shift (-h)) hd
  rw [← RingHom.comp_apply, ← RingHom.comp_apply (shift (-h)) (shift h) (C z),
    shift_comp, RingHom.id_apply, RingHom.id_apply] at hh
  simpa using map_dvd (evalRingHom 0) hh

theorem field_of_prime {R : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    {p : R[X]} (hp : Prime p) (hd : p.natDegree ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (FractionRing R) E)
      (_ : FiniteDimensional (FractionRing R) E) (j : R[X] →+* E),
      Module.finrank (FractionRing R) E = p.natDegree ∧
      (∀ z, j z = 0 ↔ p ∣ z) ∧
      (∀ r : R, j (C r) = algebraMap (FractionRing R) E (algebraMap R (FractionRing R) r)) := by
  let L := FractionRing R
  let g := algebraMap R L
  let q := p.map g
  have prim := hp.irreducible.isPrimitive hd
  have hq : Irreducible q :=
    (prim.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hp.irreducible
  have : Fact (Irreducible q) := ⟨hq⟩
  let E := AdjoinRoot q
  have hdim : Module.finrank L E = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_map_eq_of_injective (IsFractionRing.injective R L) p
  have : Module.Finite L E := Module.finite_of_finrank_pos
    (hdim.symm ▸ Nat.pos_of_ne_zero hd)
  let j := (AdjoinRoot.mk q).comp (mapRingHom g)
  refine ⟨E, inferInstance, inferInstance, inferInstance, j, hdim, ?_, ?_⟩
  · intro z
    rw [show j z = AdjoinRoot.mk q (z.map g) from rfl, AdjoinRoot.mk_eq_zero]
    exact (prim.dvd_iff_fraction_map_dvd_fraction_map L).symm
  · intro r
    rw [show j (C r) = AdjoinRoot.mk q (Polynomial.map g (C r)) from rfl,
      map_C, AdjoinRoot.mk_C]
    rfl

end Kap15.Translate
