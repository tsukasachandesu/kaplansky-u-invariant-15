import FiniteParity

/-!
# Lifting an odd extension along any field embedding

The tensor product has odd dimension, hence one of its residue fields
has odd degree. No normality or separability hypothesis is needed.
-/

namespace Kap15
open Module
open scoped TensorProduct
variable {K L T : Type} [Field K] [Field L] [Field T]
  [Algebra K L] [FiniteDimensional K L]

theorem odd_over_map (i : K →+* T) (h : Odd (finrank K L)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra T E) (_ : FiniteDimensional T E) (f : L →+* E),
      Odd (finrank T E) ∧ ∀ x : K, f (algebraMap K L x) = algebraMap T E (i x) := by
  let : Algebra K T := i.toAlgebra
  let A := T ⊗[K] L
  let j : L →ₐ[K] A := Algebra.TensorProduct.includeRight
  by_contra bad
  have he : 2 ∣ finrank T A := by
    apply Curve.algebra_parity
    intro E inst alg fin p
    by_contra hn
    have ho := Nat.not_even_iff_odd.mp (mt Even.two_dvd hn)
    apply bad
    refine ⟨E,inst,alg,fin,p.toRingHom.comp j.toRingHom,ho,?_⟩
    intro x
    change p (j (algebraMap K L x)) = _
    rw [j.commutes,IsScalarTower.algebraMap_apply K T A,p.commutes]
    rfl
  rw [show finrank T A = finrank K L by unfold A;rw [Module.finrank_baseChange]] at he
  exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr he)

end Kap15
