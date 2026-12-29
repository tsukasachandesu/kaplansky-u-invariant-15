import H4TowerEightSupport

/-! # 座標を零にしたファイバーで係数体の写像を保つ
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

open Pencil Hyperbolic Polynomial
open scoped TensorProduct
variable {n : ℕ}
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- 係数環からの全射での基底変換。 -/
def tensor_quot {D : Type} [CommRing D] (A : Type) [CommRing A] [Algebra D A] [Algebra D B]
    (s : Function.Surjective (algebraMap D B)) :
    (A ⧸ (RingHom.ker (algebraMap D B)).map (algebraMap D A)) ≃ₐ[A] A ⊗[D] B :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A _).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A)
      (Ideal.quotientKerAlgEquivOfSurjective (f:=Algebra.ofId D B) s))

theorem swap_coeff {D T : Type} [CommRing D] [CommRing T] [Algebra D A]
    [Algebra D B] [Algebra B T] (e : B ⊗[D] A ≃ₐ[B] T) (a : D) :
    ((Algebra.TensorProduct.comm D A B).toRingEquiv.trans e.toRingEquiv)
      ((algebraMap D A a) ⊗ₜ[D] (1 : B)) = algebraMap B T (algebraMap D B a) := by
  change e ((Algebra.TensorProduct.comm D _ _) ((algebraMap D A a) ⊗ₜ[D] (1:B))) = _
  rw [Algebra.TensorProduct.comm_tmul, ← Algebra.TensorProduct.algebraMap_apply',
      IsScalarTower.algebraMap_apply D B (B ⊗[D] A) a]
  exact e.commutes _

theorem base_slice {D : Type} [CommRing D] (s c : D) (v : Fin n → D)
    (E : Type) [CommRing E] [Algebra D E] :
    ∃ e : Slice s c v ⊗[D] E ≃+*
        Slice (algebraMap D E s) (algebraMap D E c) (algebraMap D E ∘ v),
      ∀ a : D, e ((algebraMap D (Slice s c v) a) ⊗ₜ[D] (1 : E)) =
        algebraMap E _ (algebraMap D E a) := by
  let T := Slice (algebraMap D E s) (algebraMap D E c) (algebraMap D E ∘ v)
  have ex : Nonempty ((E ⊗[D] Slice s c v) ≃ₐ[E] T) := by
    refine ⟨(Algebra.TensorProduct.tensorQuotientEquiv (R := D) E _ E
      (Ideal.span {Hyperbolic.relation s c v})).trans
      (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv D E) ?_)⟩
    simp only [Ideal.map_span, Set.image_singleton]
    simp [Hyperbolic.relation,MvPolynomial.algebraTensorAlgEquiv_tmul]
  obtain ⟨e⟩ := ex
  exact ⟨_,swap_coeff e⟩

theorem cylinder_slice (c : F) (v : Fin n → F) :
    ∃ e : Slice 0 c v ≃+* (Model c v)[X],
      ∀ a, e (algebraMap F _ a) = C (algebraMap F _ a) := by
  let I := Ideal.span {quad c v}
  let g := univariate 0 c v
  have h : Ideal.span {C (MvPolynomial.C (0 : F)) * X + C (quad c v)} = I.map C := by
    rw [map_zero,map_zero,zero_mul,zero_add]
    simp [I,Ideal.map_span]
  let e := (Ideal.polynomialQuotientEquivQuotientPolynomial I).symm
  refine ⟨(g.toRingEquiv.trans (Ideal.quotEquivOfEq h)).trans e,fun a => ?_⟩
  change e ((Ideal.quotEquivOfEq h) (g (algebraMap F _ a))) = _
  rw [g.commutes]
  change e ((Ideal.quotEquivOfEq h) (Ideal.Quotient.mk _ (C (MvPolynomial.C a)))) = _
  rw [Ideal.quotEquivOfEq_mk]
  simp only [e,Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk,map_C]
  rfl

#print axioms base_slice
#print axioms cylinder_slice
end H4.Tower.Eight
end
