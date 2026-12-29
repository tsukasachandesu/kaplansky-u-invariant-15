import H4AffinePencil
import H4AffineSpaceTwo

/-! A hyperbolic pair in the affine equation. The coordinate t cuts out
a cylinder over a smaller quadric at 0 and affine space at t ≠ 0. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts.Hyperbolic
open Kap15.H4Coordinates.Cuts.Pencil
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {D F : Type} [CommRing D] [Field F] {n : ℕ}

def relation (s c : D) (b : Fin n → D) : MvPolynomial (Fin (n+1)) D :=
  C s * X 0 + (C c + ∑ i, C (b i) * X i.succ ^ 2)

abbrev Slice (s c : D) (b : Fin n → D) :=
  MvPolynomial (Fin (n+1)) D ⧸ Ideal.span {relation s c b}

def base (s c : D) (b : Fin n → D) (E : Type) [CommRing E] [Algebra D E] :
    Slice s c b ⊗[D] E ≃+* Slice (algebraMap D E s) (algebraMap D E c) (algebraMap D E ∘ b) := by
  refine (Algebra.TensorProduct.comm D _ E).toRingEquiv.trans ?_
  refine ((Algebra.TensorProduct.tensorQuotientEquiv (R := D) E _ E
    (Ideal.span {relation s c b})).trans
    (Ideal.quotientEquivAlg _ _ (algebraTensorAlgEquiv D E) ?_)).toRingEquiv
  simp only [Ideal.map_span, Set.image_singleton]
  simp [relation,algebraTensorAlgEquiv_tmul]

private theorem coeff_C (c : D) :
    MvPolynomial.finSuccEquiv D n (C c) = Polynomial.C (C c) := by
  rw [MvPolynomial.finSuccEquiv_apply,eval₂Hom_C]
  rfl

def univariate (s c : D) (b : Fin n → D) :
    Slice s c b ≃ₐ[D] Polynomial (MvPolynomial (Fin n) D) ⧸
      Ideal.span {Polynomial.C (C s) * Polynomial.X + Polynomial.C (quad c b)} := by
  refine Ideal.quotientEquivAlg _ _ (MvPolynomial.finSuccEquiv D n) ?_
  rw [Ideal.map_span,Set.image_singleton]
  change _ = Ideal.span {MvPolynomial.finSuccEquiv D n (relation s c b)}
  rw [relation]
  simp only [map_add,map_mul,map_pow,map_sum,coeff_C,finSuccEquiv_X_zero,finSuccEquiv_X_succ,quad]

def cylinder (c : F) (b : Fin n → F) :
    Slice 0 c b ≃+* Polynomial (Model c b) := by
  have e := (Ideal.polynomialQuotientEquivQuotientPolynomial (Ideal.span {quad c b})).symm
  rw [Ideal.map_span,Set.image_singleton] at e
  have f := (univariate 0 c b).toRingEquiv
  rw [map_zero,map_zero,zero_mul,zero_add] at f
  exact f.trans e

def plane (s c : F) (b : Fin n → F) (hs : s ≠ 0) :
    Slice s c b ≃+* MvPolynomial (Fin n) F := by
  let z := -(C s⁻¹ * quad c b)
  have eq : Polynomial.C (C s) * Polynomial.X + Polynomial.C (quad c b) =
      Polynomial.C (C s) * (Polynomial.X - Polynomial.C z) := by
    rw [mul_sub,← map_mul,show C s * z = -quad c b by
      rw [show z = -(C s⁻¹ * quad c b) from rfl,mul_neg,←mul_assoc,←map_mul,mul_inv_cancel₀ hs,map_one,one_mul],
      map_neg,sub_neg_eq_add]
  have f := (univariate s c b).toRingEquiv
  rw [eq,Ideal.span_singleton_mul_left_unit ((hs.isUnit.map C).map Polynomial.C)] at f
  exact f.trans (Polynomial.quotientSpanXSubCAlgEquiv z).toRingEquiv

theorem slice_factorial [CharZero F] (s c : F) (b : Fin (n+5) → F) (hb : ∀ i, b i ≠ 0) :
    IsDomain (Slice s c b) ∧ UniqueFactorizationMonoid (Slice s c b) := by
  by_cases h : s = 0
  · subst s
    obtain ⟨hd,hf⟩ := Pencil.factorial c b hb
    let f := cylinder c b
    exact ⟨f.injective.isDomain f,f.symm.toMulEquiv.uniqueFactorizationMonoid
      (inferInstance : UniqueFactorizationMonoid (Polynomial (Model c b)))⟩
  · let f := plane s c b h
    exact ⟨f.injective.isDomain f,f.symm.toMulEquiv.uniqueFactorizationMonoid
      (inferInstance : UniqueFactorizationMonoid (MvPolynomial (Fin (n+5)) F))⟩

#print axioms slice_factorial
end Kap15.H4Coordinates.Cuts.Hyperbolic
end
