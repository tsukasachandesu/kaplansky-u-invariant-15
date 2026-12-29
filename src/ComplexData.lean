import Mathlib

/-!
# Dimension and exactness data for the Clifford complex
-/

namespace Kap15.Hilbert
open scoped Pointwise

structure ComplexData {F L : Type} [Field F] [Field L] [Algebra F L]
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
  div : ∀ U, U.FG → 16384 ∣ Module.finrank F ((T U).map (d.restrictScalars F))
  sub : ∀ U, (T U).map (d.restrictScalars F) ≤
    T (V * U) ⊓ LinearMap.ker (d.restrictScalars F)
  sup : ∀ U, V • (T U ⊓ LinearMap.ker (d.restrictScalars F)) ≤
    (T U).map (d.restrictScalars F)

end Kap15.Hilbert
