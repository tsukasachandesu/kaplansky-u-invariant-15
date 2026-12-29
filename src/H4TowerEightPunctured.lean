import H4TowerEightBoundary

/-! # 双曲対の最初の座標を可逆にした開集合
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

/-- Hyperbolic.plane を任意の環の単元に適用できるようにする。 -/
def solve_linear (s c : A) (b : Fin n → A) (hs : IsUnit s) :
    Slice s c b ≃+* MvPolynomial (Fin n) A := by
  let z := -(MvPolynomial.C (↑(hs.unit⁻¹) : A) * quad c b)
  have eq : C (MvPolynomial.C s) * X + C (quad c b) =
      C (MvPolynomial.C s) * (X - C z) := by
    rw [mul_sub,← map_mul,show MvPolynomial.C s * z = -quad c b by
      rw [show z = -(MvPolynomial.C (↑(hs.unit⁻¹) : A) * quad c b) from rfl,
        mul_neg,← mul_assoc,← map_mul,hs.mul_val_inv,map_one,one_mul],map_neg,sub_neg_eq_add]
  have f := (univariate s c b).toRingEquiv
  rw [eq,Ideal.span_singleton_mul_left_unit ((hs.map MvPolynomial.C).map C)] at f
  exact f.trans (quotientSpanXSubCAlgEquiv z).toRingEquiv

abbrev Punctured (F : Type) [Field F] := Localization.Away (X : F[X])

theorem punctured (F : Type) [Field F] (n : ℕ) :
    PositiveZero (Spec (.of (MvPolynomial (Fin n) (Punctured F)))) := by
  let D := F[X]
  let R := MvPolynomial (Fin n) D
  let T := MvPolynomial (Fin n) (Punctured F)
  let S := (Submonoid.powers (X : D)).map (MvPolynomial.C (σ:=Fin n))
  have : IsLocalization S T := inferInstanceAs (IsLocalization
    ((Submonoid.powers (X : D)).map (MvPolynomial.C (σ:=Fin n))) (MvPolynomial (Fin n) (Punctured F)))
  let j := Spec.map (CommRingCat.ofHom (algebraMap R T))
  have : IsPreimmersion j := IsPreimmersion.of_isLocalization S
  have : Flat j := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T S))
  let e := (MvPolynomial.renameEquiv F (_root_.finSuccEquiv n)).trans
    (MvPolynomial.optionEquivRight F (Fin n))
  exact (PositiveZero.equiv e.symm.toRingEquiv (positiveZero_affine F (n+1))).restrict j

theorem away (r c : F) (b : Fin n → F) (hr : r ≠ 0) :
    let A := Slice (C r * X) (C c) (C ∘ b)
    PositiveZero (Spec (.of (A ⊗[F[X]] Punctured F))) ∧
    algebraMap F[X] A X ≠ 0 := by
  let A := Slice (C r * X) (C c) (C ∘ b)
  let D := Punctured F
  have ux : IsUnit (algebraMap F[X] D X) := IsLocalization.Away.algebraMap_isUnit X
  have h : IsUnit (algebraMap F[X] D (C r * X)) := by
    rw [map_mul]
    exact ((hr.isUnit.map C).map _).mul ux
  let e := (Hyperbolic.base (C r * X) (C c) (C ∘ b) D).trans (solve_linear _ _ _ h)
  have : IsDomain D := IsLocalization.Away.isDomain D (X_ne_zero (R:=F))
  have loc : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers (X : F[X])))
      (A ⊗[F[X]] D) := IsLocalization.tensor _ _
  have hx : IsUnit (algebraMap A (A ⊗[F[X]] D) (algebraMap F[X] A X)) :=
    IsLocalization.map_units (A ⊗[F[X]] D) (⟨_, X, Submonoid.mem_powers X, rfl⟩ :
      Algebra.algebraMapSubmonoid A (Submonoid.powers (X : F[X])))
  refine ⟨PositiveZero.equiv e (punctured F n),?_⟩
  intro z
  change algebraMap F[X] A X = 0 at z
  rw [z,map_zero] at hx
  have he := hx.map e
  rw [map_zero] at he
  exact not_isUnit_zero he

#print axioms punctured
#print axioms away
end H4.Tower.Eight
end
