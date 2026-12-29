import H4AffineSpaceTwo

/-!
# アフィン直線上での CH² の消滅判定

係数体の代数閉性を仮定しない。閉点の剰余体でのファイバーの
一意分解性から、一般ファイバーへの制限で消える類の消滅を示す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct nonZeroDivisors
namespace Kap15.H4Coordinates.Cuts
open H4.Generic.Cycles H4.Generic.Cycles.Product
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private theorem nonzero_of_localization {D : Type} [CommRing D] (S : Submonoid D)
    (B : Type) [CommRing B] [IsDomain B] [Algebra D B] [IsLocalization S B]
    (p : D) (hp : p ∈ S) : p ≠ 0 := by
  have h : IsUnit (algebraMap D B p) := IsLocalization.map_units B (⟨p,hp⟩ : S)
  exact fun e => h.ne_zero ((congrArg (algebraMap D B) e).trans (map_zero _))

variable (F : Type) [Field F] (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [Algebra F A] [Algebra.FiniteType F A] [Algebra F[X] A]

omit [Algebra F A] [Algebra.FiniteType F A] in
theorem vertical_zero
    (hU : ∀ (E : Type) [Field E] [Algebra F[X] E],
      IsDomain (A ⊗[F[X]] E) ∧ UniqueFactorizationMonoid (A ⊗[F[X]] E))
    (y : Spec (.of A)) (hy : Order.coheight y = 2)
    (q : F[X]) (hq : q ≠ 0) (hm : algebraMap F[X] A q ∈ y.asIdeal) : prime 0 y = 0 := by
  let S := Algebra.algebraMapSubmonoid A (F[X])⁰
  let B := A ⊗[F[X]] FractionRing F[X]
  have hB : IsDomain B := (hU (FractionRing F[X])).1
  have loc : IsLocalization S B := IsLocalization.tensor _ _
  have hS := nonzero_of_localization S B
  let ρ := algebraMap F[X] A
  let P := Ideal.comap ρ y.asIdeal
  have : P.IsPrime := inferInstance
  have hP : P ≠ ⊥ := by
    intro e
    exact hq (show q ∈ (⊥ : Ideal F[X]) from e ▸ (show q ∈ P from hm))
  obtain ⟨p,hp,pr⟩ := (show P.IsPrime from inferInstance).exists_mem_prime_of_ne_bot hP
  let I : Ideal F[X] := Ideal.span {p}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible pr.irreducible
  let := Ideal.Quotient.field I
  have hρ : ρ p ≠ 0 := hS _ ⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr pr.ne_zero,rfl⟩
  have e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I
  have eq : I.map ρ = Ideal.span {ρ p} := by unfold I; rw [Ideal.map_span,Set.image_singleton]
  change (A ⧸ I.map ρ) ≃ₐ[A] A ⊗[F[X]] (F[X] ⧸ I) at e
  rw [eq] at e
  obtain ⟨hd,hf⟩ := hU (F[X] ⧸ I)
  have := e.injective.isDomain e
  have := e.symm.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid hf
  exact prime_zero_of_factorial_quotient (ρ p) hρ y hy hp

theorem affineZero_line {r : ℤ}
    (hU : ∀ (E : Type) [Field E] [Algebra F[X] E],
      IsDomain (A ⊗[F[X]] E) ∧ UniqueFactorizationMonoid (A ⊗[F[X]] E))
    (hg : AffineTwoZeroAt r (Spec (.of (A ⊗[F[X]] FractionRing F[X])))) :
    AffineTwoZeroAt r (Spec (.of A)) := by
  let S := Algebra.algebraMapSubmonoid A (F[X])⁰
  have : IsLocalization S (A ⊗[F[X]] FractionRing F[X]) := IsLocalization.tensor _ _
  refine affineZero_localization F S ?_ hg
  rintro y hy _ ⟨q,hq,rfl⟩ hm
  exact vertical_zero F A hU y hy q (mem_nonZeroDivisors_iff_ne_zero.mp hq) hm

#print axioms affineZero_line
end Kap15.H4Coordinates.Cuts
end
