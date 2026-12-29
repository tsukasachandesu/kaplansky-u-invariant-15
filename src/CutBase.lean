import MotionGeneric

/-! The ring of a cone after adjoining the independent motion parameters. -/
noncomputable section
namespace Kap15.Moving
open MvPolynomial
open scoped TensorProduct nonZeroDivisors

variable {F E A τ σ : Type} [Field F] [Field E] [CommRing A] [Algebra F A] [Algebra F E]

attribute [local instance] MvPolynomial.algebraMvPolynomial

def paramEquiv (F A τ σ : Type) [Field F] [CommRing A] [Algebra F A] :
    Params τ σ A ≃ₐ[F] (Params τ σ F ⊗[F] A) :=
  (((MvPolynomial.algebraTensorAlgEquiv (σ := τ × σ) F A).symm).restrictScalars F).trans
    (Algebra.TensorProduct.comm F A (Params τ σ F))

theorem paramEquiv_C (a : A) :
    paramEquiv F A τ σ (C a) = (1 : Params τ σ F) ⊗ₜ[F] a := by
  have h := (MvPolynomial.algebraTensorAlgEquiv (σ := τ × σ) F A).symm.commutes a
  change (MvPolynomial.algebraTensorAlgEquiv F A).symm (C a) =
    a ⊗ₜ[F] (1 : Params τ σ F) at h
  simp [paramEquiv,h]

theorem paramEquiv_map (p : Params τ σ F) :
    paramEquiv F A τ σ (algebraMap (Params τ σ F) (Params τ σ A) p) = p ⊗ₜ[F] (1:A) := by
  change paramEquiv F A τ σ (MvPolynomial.map (algebraMap F A) p) = _
  simp [paramEquiv]

variable [Algebra (Params τ σ F) E] [IsScalarTower F (Params τ σ F) E]

def paramMap (F E A τ σ : Type) [Field F] [Field E] [CommRing A] [Algebra F A] [Algebra F E]
    [Algebra (Params τ σ F) E] [IsScalarTower F (Params τ σ F) E] :
    Params τ σ A →ₐ[F] E ⊗[F] A :=
  (Algebra.TensorProduct.map (IsScalarTower.toAlgHom F (Params τ σ F) E)
    (AlgHom.id F A)).comp (paramEquiv F A τ σ).toAlgHom

theorem paramMap_C (a : A) : paramMap F E A τ σ (C a) = (1:E) ⊗ₜ[F] a := by
  simp [paramMap,paramEquiv_C]

theorem paramMap_X (i : τ × σ) : paramMap F E A τ σ (X i) =
    (algebraMap (Params τ σ F) E (X i)) ⊗ₜ[F] (1:A) := by
  simp [paramMap,paramEquiv]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem param_local [IsFractionRing (Params τ σ F) E] :
    letI := (paramMap F E A τ σ).toRingHom.toAlgebra
    IsLocalization (denominators τ σ F A) (E ⊗[F] A) := by
  let P := Params τ σ F
  let j := Algebra.TensorProduct.map (IsScalarTower.toAlgHom F P E) (AlgHom.id F A)
  letI := j.toRingHom.toAlgebra
  haveI : IsScalarTower P (P ⊗[F] A) (E ⊗[F] A) := by
    refine IsScalarTower.of_algebraMap_eq (R := P) (S := P ⊗[F] A) (A := E ⊗[F] A) ?_
    intro r
    change (algebraMap P E r) ⊗ₜ[F] (1:A) = j (r ⊗ₜ[F] (1:A))
    simp [j]
  haveI : IsLocalization (Algebra.algebraMapSubmonoid (P ⊗[F] A) P⁰) (E ⊗[F] A) := by
    apply IsLocalization.tensorProduct_tensorProduct F A P⁰ E
    ext b
    change j (1 ⊗ₜ[F] b) = (1:E) ⊗ₜ[F] b
    simp [j]
  letI := (paramMap F E A τ σ).toRingHom.toAlgebra
  apply IsLocalization.of_ringEquiv_left (paramEquiv F A τ σ).toRingEquiv
    (M₁ := Algebra.algebraMapSubmonoid (P ⊗[F] A) P⁰)
  · ext a
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨p,hp,(paramEquiv_map (A := A) p).symm⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨_,⟨p,hp,rfl⟩,paramEquiv_map (A := A) p⟩
  · exact fun _ => rfl

#print axioms param_local
end Kap15.Moving
end

