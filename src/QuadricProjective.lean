import QuadricGraded
import QuadricScheme

/-!
# The projective quadric and its affine slice in Mathlib schemes

The target is Proj of the homogeneous coordinate ring, not a parameter
standing for an unspecified target. A hyperplane slice l = 1 gives a
map to this Proj, landing in D_+(l).
-/
noncomputable section
namespace Kap15.QuadricCycle.Chart
open MvPolynomial CategoryTheory AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
variable {F I : Type} [Field F] [Fintype I]

def equationIdeal (a : I → F) : Ideal (MvPolynomial I F) := Ideal.span {eqn a}

theorem equation_homogeneous (a : I → F) :
    (equationIdeal a).IsHomogeneous (homogeneousSubmodule I F) := by
  apply Ideal.homogeneous_span
  rintro x (rfl : x = eqn a)
  refine ⟨2,?_⟩
  exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X_pow _ _ _)

abbrev Cone (a : I → F) := MvPolynomial I F ⧸ equationIdeal a

def pieces (a : I → F) := Grad.pieces (homogeneousSubmodule I F) (equationIdeal a)

instance projectiveGrading (a : I → F) : GradedAlgebra (pieces a) :=
  Grad.graded _ _ (equation_homogeneous a)

abbrev projective (a : I → F) : Scheme := Proj (pieces a)

def lin (a l : I → F) : Cone a := Ideal.Quotient.mk (equationIdeal a) (slice l)

theorem lin_one (a l : I → F) : lin a l ∈ pieces a 1 := by
  refine ⟨slice l,?_,rfl⟩
  exact IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X F i).C_mul (l i))

theorem ideal_le (a l : I → F) : equationIdeal a ≤ defining a l :=
  Ideal.span_mono (by simp)

def restrict (a l : I → F) : Cone a →+* RingOf a l :=
  Ideal.Quotient.factor (ideal_le a l)

theorem restrict_lin (a l : I → F) : restrict a l (lin a l) = 1 := by
  change Ideal.Quotient.mk (defining a l) (slice l) = 1
  rw [←sub_eq_zero,←map_one (Ideal.Quotient.mk (defining a l)),←map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (by simp)

def sectionHom (a l : I → F) : Cone a →+* Γ(affine a l, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (RingOf a l))).inv.hom.comp (restrict a l)

theorem section_lin (a l : I → F) : sectionHom a l (lin a l) = 1 := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of (RingOf a l))).inv.hom
  exact (congrArg e (restrict_lin a l)).trans (map_one e)

theorem section_irrelevant (a l : I → F) :
    (HomogeneousIdeal.irrelevant (pieces a)).toIdeal.map (sectionHom a l) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  rw [←section_lin a l]
  apply Ideal.mem_map_of_mem
  exact HomogeneousIdeal.mem_irrelevant_of_mem (pieces a) (Nat.zero_lt_one) (lin_one a l)

def into_projective (a l : I → F) : affine a l ⟶ projective a :=
  Proj.fromOfGlobalSections (pieces a) (sectionHom a l) (section_irrelevant a l)

theorem lands_in_chart (a l : I → F) :
    into_projective a l ⁻¹ᵁ Proj.basicOpen (pieces a) (lin a l) = ⊤ := by
  unfold into_projective
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ (Nat.zero_lt_one)
    (lin_one a l),section_lin]
  simp

end Kap15.QuadricCycle.Chart
#print axioms Kap15.QuadricCycle.Chart.into_projective
#print axioms Kap15.QuadricCycle.Chart.lands_in_chart
