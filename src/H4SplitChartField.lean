import H4GeometricQuadric
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # 二次曲面の標準チャートの関数体と分裂体のテンソル積 -/
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct
namespace Kap15.H4Coordinates.Split
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type} [Field F] (E : Type) [Field E] [Algebra F E]

theorem fraction_domain (F : Type) [Field F] (E : Type) [Field E] [Algebra F E]
    (A : Type) [CommRing A] [IsDomain A] [Algebra F A]
    (B : Type) [Field B] [Algebra F B] [Algebra A B] [IsScalarTower F A B]
    [IsFractionRing A B] [IsDomain (E ⊗[F] A)] : IsDomain (E ⊗[F] B) := by
  let j : A →ₐ[F] E ⊗[F] A := includeRight
  let M := (nonZeroDivisors A).map j
  have inj : Function.Injective j := includeRight_injective (algebraMap F E).injective
  have safe : M ≤ nonZeroDivisors (E ⊗[F] A) := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun e =>
      nonZeroDivisors.ne_zero hx (inj (e.trans (map_zero j).symm)))
  let e := IsLocalization.tensorProductEquivOfMapIncludeRight F E (nonZeroDivisors A)
    B (Localization M)
  have : IsDomain (Localization M) := IsLocalization.isDomain_localization safe
  exact e.injective.isDomain e

variable [CharZero F] {m : ℕ} (a : Fin (m+3) → F)
  [Fact (∀ t : ChartFrac F m, t^2 ≠ radicand a + 0*t)]

theorem chart_domain (ha : ∀ i, a i ≠ 0) : IsDomain (Chart a ⊗[F] E) := by
  have := slice_tensor_domain a ha E
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[F] E) (equationsEquiv a ha).symm
  have : IsDomain (E ⊗[F] coord a) := e.injective.isDomain e
  have := fraction a
  have := fraction_domain F E (coord a) (Chart a)
  let σ := Algebra.TensorProduct.comm F (Chart a) E
  exact σ.injective.isDomain σ

@[instance_reducible] def chartField [FiniteDimensional F E] (ha : ∀ i, a i ≠ 0) : Field (Chart a ⊗[F] E) := by
  have := chart_domain E a ha
  exact fieldOfFiniteDimensional (Chart a) _

#print axioms chart_domain
#print axioms chartField
end Kap15.H4Coordinates.Split
end
