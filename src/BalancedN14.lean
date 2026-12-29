import PairAction


/-! The two half-spin differentials and a divisibility statement on the polynomial tail. -/
namespace Kap15.Hilbert
open Filter Module
open scoped Pointwise TensorProduct

def BalancedN14 (D : ℕ) (F L : Type) [Field F] [Field L] [Algebra F L] (b : Fin 14 → F)
    (x : Fin 14 → L) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (c : F), c ≠ 0 → ∀ P Q : Fin 14 → Module.End F W,
    (∀ i, P i * Q i = algebraMap F (Module.End F W) (c * b i)) →
    (∀ i, Q i * P i = algebraMap F (Module.End F W) (c * b i)) →
    (∀ i j, i ≠ j → P i * Q j + P j * Q i = 0) →
    (∀ i j, i ≠ j → Q i * P j + Q j * P i = 0) →
    let V := Submodule.span F (Set.range x)
    ∀ U : Submodule F L, U.FG → TailDeg D (sectionDim V U) →
      ∀ᶠ m in Filter.atTop,
        finrank F ((layer W (V^m*U)).map ((differential P x).restrictScalars F)) =
        finrank F ((layer W (V^m*U)).map ((differential Q x).restrictScalars F))

noncomputable def imageLayer14 {F L : Type} [Field F] [Field L] [Algebra F L] {W : Type} [AddCommGroup W] [Module F W] (P Q : Fin 14 → End F W)
    (x : Fin 14 → L) (U : Submodule F L) (s : Bool) (m : ℕ) : Submodule F (L ⊗[F] W) :=
  (layer W ((Submodule.span F (Set.range x))^m * U)).map
    ((differential (if s then P else Q) x).restrictScalars F)

end Kap15.Hilbert
