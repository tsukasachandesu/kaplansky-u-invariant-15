import H4Projective

/-! The original chart morphism agrees with the canonical Proj open immersion
after transporting the degree-zero localization to the slice ring. -/
noncomputable section
namespace Kap15.H4Coordinates
open AlgebraicGeometry CategoryTheory QuadricCycle.Chart HomogeneousLocalization
-- The Kap15 imports also use ≫ for asymptotics.
local infixr:80 " ≫ₛ " => CategoryStruct.comp
variable {F : Type} [Field F] {m : ℕ} (a : Fin (m+3) → F)

/-- Use the general linear-slice isomorphism for X_last = 1. -/
abbrev standardIso : QuadricCycle.Chart.affine a lastForm ≅ (standardOpen a).toScheme :=
  sliceIso a lastForm

theorem standardIso_ι :
    (standardIso a).hom ≫ₛ (standardOpen a).ι = into_projective a lastForm :=
  sliceIso_ι a lastForm

theorem into_openImmersion : IsOpenImmersion (into_projective a lastForm) := by
  rw [← standardIso_ι a]
  infer_instance

theorem into_range :
    letI := into_openImmersion a
    (into_projective a lastForm).opensRange = standardOpen a := by
  have := into_openImmersion a
  apply SetLike.ext'
  change Set.range (into_projective a lastForm) = _
  rw [← standardIso_ι a]
  have h := (Scheme.Hom.opensRange_comp_of_isIso (standardIso a).hom (standardOpen a).ι).trans
    (standardOpen a).opensRange_ι
  exact congrArg (fun V : (projective a).Opens => (V : Set (projective a))) h

theorem standardIso_over :
    (standardIso a).hom ≫ₛ (standardOpen a).ι ≫ₛ projectBase a = toBase a lastForm := by
  rw [← Category.assoc,standardIso_ι,chart_over_base]

#print axioms standardIso_ι
#print axioms into_openImmersion
#print axioms into_range
#print axioms standardIso_over
end Kap15.H4Coordinates
end
