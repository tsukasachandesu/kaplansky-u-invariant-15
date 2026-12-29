import H4PairCoordinates
import H4ChowLine

/-! Integral CH² for a diagonal pair r, −r in the affine part of the quadric. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts.Hyperbolic
open Kap15.H4Coordinates.Cuts.Pencil
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
variable {F E : Type} [Field F] [Field E] [CharZero F] {n : ℕ}

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem model_zero (c : F) (b : Fin (n+7) → F) (hb : ∀ i, b i ≠ 0)
    (h : b (Fin.succ 0) = -b 0) : AffineTwoZero (Spec (.of (Model c b))) := by
  let u := C (b 0) * X
  let d := fun i : Fin (n+5) => C (b i.succ.succ)
  let A := Slice u (C c) d
  let e := decompose c b h
  have := (Pencil.factorial c b hb).1
  have : IsDomain A := e.symm.injective.isDomain e.symm
  have : Algebra.FiniteType F A := Algebra.FiniteType.trans (S := F[X]) inferInstance inferInstance
  apply affineTwo_of_equiv e.toRingEquiv
  apply affineZero_line F A
  · intro K _ _
    let f := algebraMap F[X] K
    let := (f.comp C).toAlgebra
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    let i := base u (C c) d K
    have hd : ∀ j, (f ∘ d) j ≠ 0 :=
      fun j => (map_ne_zero_iff (f.comp C) (f.comp C).injective).mpr (hb j.succ.succ)
    obtain ⟨hi,hf⟩ := slice_factorial (f u) (f (C c)) (f ∘ d) hd
    exact ⟨i.injective.isDomain i,i.symm.toMulEquiv.uniqueFactorizationMonoid hf⟩
  · let K := FractionRing F[X]
    let f := algebraMap F[X] K
    have hu : f u ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective F[X] K)).mpr
      (mul_ne_zero (C_ne_zero.mpr (hb 0)) X_ne_zero)
    apply affineTwo_of_equiv (base u (C c) d K)
    exact affineTwo_of_equiv (plane _ _ _ hu) (affineSpace_two K _)

/-- The conclusion holds over any extension where the pair splits as written. -/
theorem spans_two (a : Fin (n+8) → F) (g : Spec (.of E) ⟶ Spec (.of F))
    (ha : ∀ i, a i ≠ 0) (h : a (Fin.succ (Fin.succ 0)) = -a (Fin.succ 0)) :
    Spans 2 (doubleCut a g ha) := by
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let b := extForm a g
  apply (spans_two_iff a g ha).mpr
  apply affineTwo_of_equiv (chartEquiv b).toRingEquiv
  apply model_zero _ _ (fun i => ext_ne a g ha i.succ)
  change (Spec.preimage g).hom (a (Fin.succ (Fin.succ 0))) = -(Spec.preimage g).hom (a (Fin.succ 0))
  rw [h,map_neg]

#print axioms model_zero
#print axioms spans_two
end Kap15.H4Coordinates.Cuts.Hyperbolic
end
