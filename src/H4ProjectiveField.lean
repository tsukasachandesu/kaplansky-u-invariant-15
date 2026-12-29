import H4Projective

/-! The function field of Proj of a diagonal quadric, as an algebra over the
original field. The base map comes from the structure morphism of that Proj. -/
noncomputable section
namespace Kap15.H4Coordinates
open AlgebraicGeometry CategoryTheory QuadricCycle.Chart HomogeneousLocalization
-- The Kap15 imports also use ≫ for asymptotics.
local infixr:80 " ≫ₛ " => CategoryStruct.comp
variable {F : Type} [Field F] {m : ℕ} (a : Fin (m+3) → F)

/-- Structure morphism restricted to the affine chart. -/
def baseSections : CommRingCat.of F ⟶ Γ(projective a,standardOpen a) :=
  (Scheme.ΓSpecIso (.of F)).inv ≫ₛ ((standardOpen a).ι ≫ₛ projectBase a).appTop ≫ₛ
    (standardOpen a).topIso.hom

private def baseAway : F →+* ChartSections a :=
  (fromZeroRingHom (pieces a) (Submonoid.powers (lin a lastForm))).comp (zeroMap a)

set_option backward.isDefEq.respectTransparency false in
private theorem baseSections_eq :
    baseSections a = CommRingCat.ofHom (baseAway a) ≫ₛ
      Proj.awayToSection (pieces a) (lin a lastForm) := by
  have hf : (standardOpen a).ι ≫ₛ projectBase a =
      Proj.basicOpenToSpec (pieces a) (lin a lastForm) ≫ₛ Spec.map (CommRingCat.ofHom (baseAway a)) := by
    let i := Proj.basicOpenIsoSpec (pieces a) _ (lin_one a lastForm) Nat.zero_lt_one
    apply (cancel_epi i.inv).mp
    rw [← Category.assoc]
    change Proj.awayι (pieces a) _ (lin_one a lastForm) Nat.zero_lt_one ≫ₛ projectBase a =
      i.inv ≫ₛ i.hom ≫ₛ _
    rw [Iso.inv_hom_id_assoc,projectBase,Proj.awayι_toSpecZero_assoc,← Spec.map_comp]
    rfl
  rw [baseSections,hf,Scheme.Hom.comp_appTop,Category.assoc,← Scheme.ΓSpecIso_inv_naturality_assoc]
  change _ ≫ₛ _ ≫ₛ (Proj.basicOpenToSpec (pieces a) (lin a lastForm)).app ⊤ ≫ₛ _ = _
  rw [Proj.basicOpenToSpec_app_top]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]

theorem sections_const (ha : ∀ i, a i ≠ 0) (c : F) :
    sectionsEquiv a ha (algebraMap F (RingOf a lastForm) c) = baseSections a c := by
  have eq : (dehomEquiv a lastForm).symm (algebraMap F (RingOf a lastForm) c) = baseAway a c := by
    apply (dehomEquiv a lastForm).injective
    rw [RingEquiv.apply_symm_apply]
    let x := constMap a c
    have hx : x ∈ pieces a (0 • (1 : ℕ)) := (zeroMap a c).property
    have e : baseAway a c = Away.mk (pieces a) (lin_one a lastForm) 0 x hx := by
      apply val_injective
      rw [Away.val_mk]
      change Localization.mk x (1 : Submonoid.powers (lin a lastForm)) = _
      congr 1
    rw [e]
    exact (dehom_mk a lastForm 0 x hx).symm
  rw [baseSections_eq]
  change (Proj.awayToSection (pieces a) (lin a lastForm)) ((dehomEquiv a lastForm).symm _) = _
  rw [eq]
  rfl

variable [Fact (∀ t : ChartFrac F m, t^2 ≠ radicand a + 0*t)]
  (ha : ∀ i, a i ≠ 0)

def projectiveField (ha : ∀ i, a i ≠ 0) :
    letI := (projective_integral_open a ha).1
    Chart a ≃+* (projective a).functionField := by
  letI := (projective_integral_open a ha).1
  letI := (projective_integral_open a ha).2
  exact chartField a (standardOpen a) (standardAffine a)
    ((equationsEquiv a ha).symm.toRingEquiv.trans (sectionsEquiv a ha))

/-- The field map agrees with restriction to the generic point on all chart functions. -/
theorem projectiveField_apply (p : RingOf a lastForm) :
    letI := (projective_integral_open a ha).1
    letI := (projective_integral_open a ha).2
    projectiveField a ha (equationsEquiv a ha p).val =
      (projective a).germToFunctionField (standardOpen a) (sectionsEquiv a ha p) := by
  have := (projective_integral_open a ha).1
  have := (projective_integral_open a ha).2
  have h := chartField_apply a (standardOpen a) (standardAffine a)
    ((equationsEquiv a ha).symm.toRingEquiv.trans (sectionsEquiv a ha))
    (equationsEquiv a ha p)
  rw [RingEquiv.trans_apply,show (equationsEquiv a ha).symm.toRingEquiv (equationsEquiv a ha p) = p from
    (equationsEquiv a ha).symm_apply_apply p] at h
  exact h

/-- The coordinates of the quadratic extension map to the affine coordinates
on D₊(X_last), i.e. the germs of the ratios X_i / X_last. -/
theorem projectiveField_standard (i : Fin (m+3)) :
    letI := (projective_integral_open a ha).1
    letI := (projective_integral_open a ha).2
    projectiveField a ha (Hilbert.standard a i) =
      (projective a).germToFunctionField (standardOpen a)
        (sectionsEquiv a ha (coordinate a lastForm i)) := by
  have he : (equationsEquiv a ha (coordinate a lastForm i)).val = Hilbert.standard a i := by
    change MvPolynomial.aeval (R := F) (Hilbert.standard a) (MvPolynomial.X i) = _
    exact MvPolynomial.aeval_X _ _
  rw [← he]
  exact projectiveField_apply a ha _

def projectiveBaseMap (ha : ∀ i, a i ≠ 0) :
    letI := (projective_integral_open a ha).1
    F →+* (projective a).functionField :=
  letI := (projective_integral_open a ha).1
  letI := (projective_integral_open a ha).2
  (baseSections a ≫ₛ (projective a).germToFunctionField (standardOpen a)).hom

theorem projectiveField_const (c : F) :
    letI := (projective_integral_open a ha).1
    projectiveField a ha (algebraMap F (Chart a) c) = projectiveBaseMap a ha c := by
  have h := projectiveField_apply a ha (algebraMap F (RingOf a lastForm) c)
  dsimp only at h
  rw [AlgEquiv.commutes,sections_const] at h
  exact h

def projectiveAlgEquiv (ha : ∀ i, a i ≠ 0) :
    letI := (projective_integral_open a ha).1
    letI := (projectiveBaseMap a ha).toAlgebra
    Chart a ≃ₐ[F] (projective a).functionField :=
  letI := (projective_integral_open a ha).1
  letI := (projectiveBaseMap a ha).toAlgebra
  { projectiveField a ha with commutes' := projectiveField_const a ha }

#print axioms projectiveField
#print axioms projectiveField_apply
#print axioms projectiveField_standard
#print axioms projectiveAlgEquiv
end Kap15.H4Coordinates
end
