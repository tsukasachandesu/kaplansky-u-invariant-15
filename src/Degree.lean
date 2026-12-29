import Mathlib

/-!
# A lower bound on the index via successive doubling

A certificate for index at least 2^h consists of a division algebra of
dimension 4^r, r ≥ h, followed by any number of matrix doublings. The
type of the algebra is an index of the inductive predicate.
-/

namespace Kap15
open scoped TensorProduct

abbrev TwoMat (D : Type) := Matrix (Fin 2) (Fin 2) D

inductive IndexBound (K : Type) [Field K] (h : ℕ) :
    ∀ (A : Type) [Ring A] [Algebra K A], Prop
  | division {D : Type} [Ring D] [Algebra K D] [Module.Finite K D] [Nontrivial D]
      [NoZeroDivisors D] {r : ℕ} (hr : h ≤ r) (dim : Module.finrank K D = 4 ^ r) :
      IndexBound K h D
  | matrix {D : Type} [Ring D] [Algebra K D] (prev : IndexBound K h D) :
      IndexBound K h (TwoMat D)
  | equiv {A B : Type} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
      (e : A ≃ₐ[K] B) (prev : IndexBound K h B) : IndexBound K h A

def ScalarCenter (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] : Prop :=
  ∀ x : A, (∀ y : A, x * y = y * x) → ∃ r : K, x = algebraMap K A r

variable {K : Type} [Field K] {A B : Type} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    {h g : ℕ}

theorem IndexBound.weaken (ht : IndexBound K h A) (hg : g ≤ h) : IndexBound K g A := by
  induction ht with
  | division hr dim => exact .division (le_trans hg hr) dim
  | matrix _ ih => exact .matrix ih
  | equiv e _ ih => exact .equiv e ih

theorem IndexBound.dim_le (ht : IndexBound K h A) : 4 ^ h ≤ Module.finrank K A := by
  induction ht with
  | division hr dim =>
    rw [dim]
    exact Nat.pow_le_pow_right (by decide) hr
  | matrix _ ih =>
    rw [Module.finrank_matrix, Fintype.card_fin]
    omega
  | equiv e _ ih =>
    rw [e.toLinearEquiv.finrank_eq]
    exact ih

theorem IndexBound.domain (ht : IndexBound K h A) (hd : Module.finrank K A ≤ 4 ^ h) :
    NoZeroDivisors A := by
  induction ht with
  | division _ _ => infer_instance
  | matrix ht _ =>
    have hs := ht.dim_le
    have hp : 0 < 4 ^ h := by positivity
    rw [Module.finrank_matrix, Fintype.card_fin] at hd
    omega
  | equiv e _ ih =>
    rw [e.toLinearEquiv.finrank_eq] at hd
    have := ih hd
    exact Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _)

theorem ScalarCenter.transfer (ha : ScalarCenter K A) (e : A ≃ₐ[K] B) :
    ScalarCenter K B := by
  intro x hx
  obtain ⟨r, hr⟩ := ha (e.symm x) fun y => by
    apply e.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    exact hx (e y)
  exact ⟨r, by simpa only [AlgEquiv.apply_symm_apply, AlgEquiv.commutes] using congrArg e hr⟩

theorem ScalarCenter.of_matrix (hm : ScalarCenter K (TwoMat A)) : ScalarCenter K A := by
  intro x hx
  obtain ⟨r, hr⟩ := hm (Matrix.scalar (Fin 2) x) (Matrix.scalar_commute x hx)
  refine ⟨r, ?_⟩
  change Matrix.scalar (Fin 2) x = Matrix.scalar (Fin 2) (algebraMap K A r) at hr
  have h := congrArg (fun m : TwoMat A => m 0 0) hr
  simpa using h

noncomputable def extendEquiv (E : Type) [Field E] [Algebra K E] (e : A ≃ₐ[K] B) :
    E ⊗[K] A ≃ₐ[E] E ⊗[K] B :=
  { (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[K] E) e).toRingEquiv with
    commutes' := fun q => by
      change (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[K] E) e) (q ⊗ₜ[K] 1) = _
      simp [Algebra.TensorProduct.algebraMap_apply] }

noncomputable def reassociate (K L E A : Type) [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [Ring A] [Algebra K A] : E ⊗[K] A ≃ₐ[E] E ⊗[L] (L ⊗[K] A) :=
  AlgEquiv.ofLinearEquiv
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K L E E A).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)

end Kap15
