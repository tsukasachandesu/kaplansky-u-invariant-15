import WeakAlgebra
import TensorSections

/-! All the section congruences descend along any field homomorphism.
No disjointness assumption is needed because the tensor product can be
tested as a commutative algebra. -/
namespace Kap15.Hilbert
open Module Submodule
open scoped TensorProduct Pointwise
variable {F E : Type} [Field F] [Field E] {m k : ℕ} {a : Fin m → F}

theorem WeakParity.of_map (j : F →+* E) (h : WeakParity k (fun i => j (a i))) :
    WeakParity k a := by
  let : Algebra F E := j.toAlgebra
  intro T _ _ x _ hx U hu hd
  let f : T →ₐ[F] E ⊗[F] T := Algebra.TensorProduct.includeRight
  have he := tensor_section E x U
  rw [← he] at hd ⊢
  exact h.algebra (E ⊗[F] T) (fun i => f (x i)) (tensor_zero E hx) _
    (tensor_fg E hu) hd

theorem GrowthParity.of_map (j : F →+* E) (h : GrowthParity k (fun i => j (a i))) :
    GrowthParity k a := by
  let : Algebra F E := j.toAlgebra
  intro T _ _ x _ hx U hu hd
  let f : T →ₐ[F] E ⊗[F] T := Algebra.TensorProduct.includeRight
  have he := tensor_section E x U
  rw [← he] at hd ⊢
  exact h.algebra (E ⊗[F] T) (fun i => f (x i)) (tensor_zero E hx) _
    (tensor_fg E hu) hd

#print axioms WeakParity.of_map
#print axioms GrowthParity.of_map
end Kap15.Hilbert
