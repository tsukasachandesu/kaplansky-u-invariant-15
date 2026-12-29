import H4ChowUFD

/-! Vanishing for affine space in H4's integral cycle quotient.
The induction on affine coordinates follows TauCeti's Chow/AffineBundle.lean.
For codimension two, a projection to the line suffices. All closed fibers
are factorial and the generic fiber is affine space of one lower dimension. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace Kap15.H4Coordinates.Cuts
open H4.Generic.Cycles H4.Generic.Cycles.Product
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open scoped nonZeroDivisors

theorem affineTwo_of_equiv {r : ℤ} {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : AffineTwoZeroAt r (Spec (.of B))) : AffineTwoZeroAt r (Spec (.of A)) := by
  let j := (Scheme.Spec.mapIso e.toCommRingCatIso.op).inv
  intro y hy
  rw [← Low.openChow_prime j]
  rw [h _ (by rwa [coheight_eq_of_isOpenImmersion]),map_zero]

private theorem polynomial_fiber {D : Type} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    {n : ℕ} (p : D) (hp : Prime p) :
    let B := MvPolynomial (Fin n) D ⧸ Ideal.span {C p}
    IsDomain B ∧ UniqueFactorizationMonoid B := by
  let I := Ideal.span {p}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let := Ideal.Quotient.field I
  let A := MvPolynomial (Fin n) D
  have e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).trans
    (algebraTensorAlgEquiv D (D ⧸ I))
  have h : I.map (algebraMap D A) = Ideal.span {C p} := by
    rw [show I = Ideal.span {p} from rfl,Ideal.map_span,Set.image_singleton]
    rfl
  dsimp only
  rw [← h]
  exact ⟨e.injective.isDomain e,e.toRingEquiv.symm.toMulEquiv.uniqueFactorizationMonoid
    (inferInstance : UniqueFactorizationMonoid (MvPolynomial (Fin n) (D ⧸ I)))⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem polynomial_step {k : Type} [Field k] {n : ℕ}
    (h : AffineTwoZero (Spec (.of (MvPolynomial (Fin n) (FractionRing (Polynomial k)))))) :
    AffineTwoZero (Spec (.of (MvPolynomial (Fin n) (Polynomial k)))) := by
  let D := Polynomial k
  let A := MvPolynomial (Fin n) D
  have : Algebra.FiniteType k A := Algebra.FiniteType.trans (R := k) (S := D) (A := A) inferInstance inferInstance
  refine affineZero_localization k (nonZeroDivisors D |>.map (C (σ := Fin n))) ?_ h
  rintro y hy _ ⟨q,hq,rfl⟩ hmem
  let P := y.asIdeal.comap (C (σ := Fin n) (R := D))
  have hn : P ≠ ⊥ := fun he => nonZeroDivisors.ne_zero hq
    (show q ∈ (⊥ : Ideal D) from he ▸ (show q ∈ P from hmem))
  obtain ⟨p,hp,pr⟩ := (show P.IsPrime from inferInstance).exists_mem_prime_of_ne_bot hn
  obtain ⟨hd,hf⟩ := polynomial_fiber (n := n) p pr
  exact prime_zero_of_factorial_quotient (C p)
    ((map_ne_zero_iff _ (C_injective _ _)).mpr pr.ne_zero) y hy hp

theorem affineSpace_two (k : Type) [Field k] (n : ℕ) :
    AffineTwoZero (Spec (.of (MvPolynomial (Fin n) k))) := by
  induction n generalizing k with
  | zero =>
    apply affineTwo_of_equiv (isEmptyRingEquiv k (Fin 0))
    intro y hy
    rw [Subsingleton.elim y (genericPoint (Spec (.of k))),Curve.generic_height] at hy
    norm_num at hy
  | succ n ih =>
    let e := (renameEquiv k (_root_.finSuccEquiv n)).trans (optionEquivRight k (Fin n))
    exact affineTwo_of_equiv e.toRingEquiv (polynomial_step (k := k) (ih _))

#print axioms affineSpace_two
end Kap15.H4Coordinates.Cuts
end
