import H4HyperbolicSquare
import H4AffineIsometry
import H4NineReduction

/-! It suffices to consider 1 + q = 0 for anisotropic q of rank eight. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace Kap15.H4Coordinates.Cuts.Pencil
set_option maxHeartbeats 470000

theorem isotropic_zero {F : Type} [Field F] [CharZero F] {n : ℕ}
    (c : F) (b : Fin (n+7) → F) (hb : ∀ i, b i ≠ 0) (hi : ¬ Aniso b) :
    AffineTwoZero (Spec (.of (Model c b))) := by
  unfold Aniso at hi
  push Not at hi
  obtain ⟨x,hx,hne⟩ := hi
  obtain ⟨d,hd,h,⟨e⟩⟩ := split_form hb ⟨x,hne,hx⟩
  exact affineTwo_of_equiv (modelOfIsometry c e).toRingEquiv (Hyperbolic.model_zero c d hd h)

theorem isotropic_spans {F E : Type} [Field F] [Field E] [CharZero F] {n : ℕ}
    (a : Fin (n+8) → F) (g : Spec (.of E) ⟶ Spec (.of F)) (ha : ∀ i, a i ≠ 0)
    (hi : ¬ Aniso (tail (extForm a g))) : Spans 2 (doubleCut a g ha) := by
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  apply (spans_two_iff a g ha).mpr
  apply affineTwo_of_equiv (chartEquiv (extForm a g)).toRingEquiv
  exact isotropic_zero _ _ (fun i => ext_ne a g ha i.succ) hi

private theorem normalize {F : Type} [Field F] (c : F) (hc : c ≠ 0) (b : Fin 8 → F) :
    Ideal.span {quad 1 (fun i => c⁻¹ * b i)} = Ideal.span {quad c b} := by
  have h : quad 1 (fun i => c⁻¹ * b i) = C c⁻¹ * quad c b := by
    unfold quad
    rw [mul_add,← map_mul,inv_mul_cancel₀ hc,Finset.mul_sum]
    simp only [map_mul,mul_assoc]
  rw [h,Ideal.span_singleton_mul_left_unit ((inv_ne_zero hc).isUnit.map C)]

def AnisoEight : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (b : Fin 8 → K), Aniso b →
    AffineTwoZero (Spec (.of (Model 1 b)))

theorem nine_iff_anisoEight : Nine ↔ AnisoEight := by
  constructor
  · intro h K _ _ b hb
    exact h 1 one_ne_zero b (anisotropic_coeff_ne_zero b hb)
  · intro h K _ _ c hc b hb
    by_cases hi : Aniso b
    · have hi' : Aniso (fun i => c⁻¹ * b i) := by
        intro x hx
        apply hi
        simp only [mul_assoc,← Finset.mul_sum] at hx
        exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hc)
      unfold Model
      rw [← normalize c hc b]
      exact h _ hi'
    · exact isotropic_zero (n := 1) c b hb hi

theorem squareGeneration_iff_anisoEight : SquareGeneration ↔ AnisoEight :=
  squareGeneration_iff_affine.trans (affineVanishing_iff_nine.trans nine_iff_anisoEight)

#print axioms isotropic_zero
#print axioms isotropic_spans
#print axioms squareGeneration_iff_anisoEight
end Kap15.H4Coordinates.Cuts.Pencil
end
