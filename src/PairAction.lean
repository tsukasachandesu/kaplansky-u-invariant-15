import TailComplex

/-! Degree-one operators that interchange the two images. -/
namespace Kap15.Hilbert
open Module
open scoped Pointwise TensorProduct

variable {F L R M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] [AddCommGroup M] [Module F M]
    [Module L M] [IsScalarTower F L M]

noncomputable def pairScalar (B : R →ₗ[F] R →ₗ[F] F) (g : R →ₗ[F] L) (v w : R) : L :=
  g v ^ 2 * algebraMap F L (B w w) - 2 * g v * g w * algebraMap F L (B v w) +
    g w ^ 2 * algebraMap F L (B v v)

structure PairAction (B : R →ₗ[F] R →ₗ[F] F) (g : R →ₗ[F] L)
    (C : R → R → Bool → Module.End L M) (Y : Bool → ℕ → Submodule F M) : Prop where
  send : ∀ v w s n z, z ∈ Y s n → C v w s z ∈ Y (!s) (n+1)
  square : ∀ v w s z, C v w (!s) (C v w s z) = pairScalar B g v w • z
  anti : ∀ v w r t, B v r = 0 → B v t = 0 → B w r = 0 → B w t = 0 →
    ∀ s z, C v w (!s) (C r t s z) + C r t (!s) (C v w s z) = 0

noncomputable def imageLayer {W : Type} [AddCommGroup W] [Module F W] (P Q : Fin 16 → End F W)
    (x : Fin 16 → L) (U : Submodule F L) (s : Bool) (m : ℕ) : Submodule F (L ⊗[F] W) :=
  (layer W ((Submodule.span F (Set.range x))^m * U)).map
    ((differential (if s then P else Q) x).restrictScalars F)

end Kap15.Hilbert
