import H4Cone

/-! Identify the actual degree-zero localization and show that Proj of the quadric
is integral. The zero homogeneous prime lies in the chosen affine open. -/
noncomputable section
namespace Kap15.H4Coordinates
open AlgebraicGeometry CategoryTheory MvPolynomial QuadricCycle.Chart HomogeneousLocalization

variable {F : Type} [Field F] {m : ℕ} (a : Fin (m+3) → F)
abbrev standardOpen := Proj.basicOpen (pieces a) (lin a lastForm)
abbrev ChartSections := Away (pieces a) (lin a lastForm)

def sectionsEquiv (_ha : ∀ i, a i ≠ 0) : RingOf a lastForm ≃+* Γ(projective a,standardOpen a) :=
  (dehomEquiv a lastForm).symm.trans
    (Proj.basicOpenIsoAway (pieces a) _ (lin_one a lastForm) Nat.zero_lt_one).commRingCatIsoToRingEquiv

theorem standardAffine : IsAffineOpen (standardOpen a) :=
  Proj.isAffineOpen_basicOpen (pieces a) _ (lin_one a lastForm) Nat.zero_lt_one

private theorem proj_reduced [IsDomain (Cone a)] : AlgebraicGeometry.IsReduced (projective a) := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro x
  let P := x.asHomogeneousIdeal.toIdeal
  have : P.IsPrime := x.isPrime
  have : _root_.IsReduced (CommRingCat.of (AtPrime (pieces a) P)) :=
    isReduced_of_injective (algebraMap (AtPrime (pieces a) P) (Localization.AtPrime P))
      (val_injective P.primeCompl)
  exact isReduced_of_injective (Proj.stalkIso (pieces a) x).hom.hom
    (Proj.stalkIso (pieces a) x).commRingCatIsoToRingEquiv.injective

variable [Fact (∀ t : ChartFrac F m, t^2 ≠ radicand a + 0*t)]

theorem projective_integral_open (ha : ∀ i, a i ≠ 0) :
    IsIntegral (projective a) ∧ Nonempty (standardOpen a) := by
  have := coneDomain a ha
  have := affineDomain a ha
  have nz : lin a lastForm ≠ 0 := by
    intro h
    have e := restrict_lin a lastForm
    rw [h,map_zero] at e
    exact zero_ne_one e
  let η : ProjectiveSpectrum (pieces a) :=
    ⟨⊥,show (⊥ : Ideal (Cone a)).IsPrime from Ideal.isPrime_bot,fun h =>
      nz (h (HomogeneousIdeal.mem_irrelevant_of_mem (pieces a) Nat.zero_lt_one
        (lin_one a lastForm)))⟩
  have generic : IsGenericPoint η Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact (ProjectiveSpectrum.le_iff_mem_closure _ η y).mp (show
      (⊥ : HomogeneousIdeal (pieces a)) ≤ y.asHomogeneousIdeal from bot_le)
  have ir : IrreducibleSpace (projective a) := (irreducibleSpace_def _).mpr generic.isIrreducible
  have := proj_reduced a
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _,⟨⟨η,nz⟩⟩⟩

#print axioms sectionsEquiv
#print axioms projective_integral_open
end Kap15.H4Coordinates
end
