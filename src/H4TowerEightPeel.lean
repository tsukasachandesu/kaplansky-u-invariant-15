import H4TowerEightCylinder
import H4TowerEightPunctured
import H4TowerEightZero

/-! # 双曲対を一つ除いてよい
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

variable [CharZero F] {P : Witness F}

abbrev Tail (b : Fin (n+2) → F) : Fin n → F := fun i => b i.succ.succ
abbrev On (P : Witness F) (c : F) (b : Fin n → F) :=
  Generates (A:=Model c b) P (algebraMap F (Model c b))
abbrev Over (P : Witness F) (c : F) (b : Fin n → F) :=
  Generates (A:=(Model c b)[X]) P ((C (R:=Model c b)).comp (algebraMap F (Model c b)))

theorem peel (c : F) (b : Fin (n+5) → F) (hb : ∀ i, b i ≠ 0)
    (h : b (Fin.succ 0) = -b 0) (ih : Over P c (Tail b)) : On P c b := by
  let t := Tail b
  let A := Slice (C (b 0) * X) (C c) (C ∘ t)
  let e := decompose c b h
  obtain ⟨hd,hf⟩ := Pencil.factorial c b hb
  have : IsDomain A := e.symm.injective.isDomain e.symm
  have : UniqueFactorizationMonoid A := e.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid hf
  have : Algebra.FiniteType F A := Algebra.FiniteType.trans (S:=F[X]) inferInstance inferInstance
  let u := algebraMap F[X] A X
  let D := Punctured F
  have loc : IsLocalization.Away u (A ⊗[F[X]] D) := by
    have ht : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers (X : F[X])))
        (A ⊗[F[X]] D) := IsLocalization.tensor _ _
    rwa [Algebra.algebraMapSubmonoid,Submonoid.map_powers] at ht
  obtain ⟨aff,hu⟩ := away (b 0) c t (hb 0)
  have z : Generates (A:=A) P ((algebraMap F[X] A).comp C) :=
    of_principal_open (F:=F) (A:=A) u hu (A ⊗[F[X]] D) aff (at_zero (b 0) c t ih)
  exact z.iso e.toRingEquiv (RingHom.ext fun x => e.commutes x)

theorem peel_cylinder (c : F) (b : Fin (n+7) → F) (hb : ∀ i, b i ≠ 0)
    (h : b (Fin.succ 0) = -b 0) (ih : On P c (Tail b)) : On P c b := by
  have : IsDomain (Model c (Tail b)) :=
    (Pencil.factorial c (Tail b) (fun i => hb i.succ.succ)).1
  exact peel c b hb h (Generates.cylinder ih)

#print axioms peel
#print axioms peel_cylinder
end H4.Tower.Eight
end
