import TailComplex


/-! The two half-spin differentials and a divisibility statement on the polynomial tail. -/
namespace Kap15.Hilbert
open Filter Module
open scoped Pointwise TensorProduct

def BalancedN (D : ℕ) (F L : Type) [Field F] [Field L] [Algebra F L] (b : Fin 16 → F)
    (x : Fin 16 → L) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (c : F), c ≠ 0 → ∀ P Q : Fin 16 → Module.End F W,
    (∀ i, P i * Q i = algebraMap F (Module.End F W) (c * b i)) →
    (∀ i, Q i * P i = algebraMap F (Module.End F W) (c * b i)) →
    (∀ i j, i ≠ j → P i * Q j + P j * Q i = 0) →
    (∀ i j, i ≠ j → Q i * P j + Q j * P i = 0) →
    let V := Submodule.span F (Set.range x)
    ∀ U : Submodule F L, U.FG → TailDeg D (sectionDim V U) →
      ∀ᶠ m in Filter.atTop,
        finrank F ((layer W (V^m*U)).map ((differential P x).restrictScalars F)) =
        finrank F ((layer W (V^m*U)).map ((differential Q x).restrictScalars F))

structure TailComplexN (D : ℕ) {F L : Type} [Field F] [Field L] [Algebra F L]
    (k : ℕ) (V : Submodule F L) where
  M : Type
  [ac : AddCommGroup M]
  [fm : Module F M]
  [lm : Module L M]
  [tower : IsScalarTower F L M]
  [fin : FiniteDimensional L M]
  T : Submodule F L → Submodule F M
  d : M →ₗ[L] M
  fg : ∀ U, U.FG → (T U).FG
  rank : ∀ U, U.FG → Module.finrank F (T U) = 16384*k*Module.finrank F U
  action : ∀ U, T (V * U) = V • T U
  div : ∀ U, U.FG → TailDeg D (sectionDim V U) →
    ∀ᶠ m in atTop, 16384 ∣ Module.finrank F ((T (V^m*U)).map (d.restrictScalars F))
  sub : ∀ U, (T U).map (d.restrictScalars F) ≤
    T (V * U) ⊓ LinearMap.ker (d.restrictScalars F)
  sup : ∀ U, V • (T U ⊓ LinearMap.ker (d.restrictScalars F)) ≤
    (T U).map (d.restrictScalars F)

end Kap15.Hilbert


