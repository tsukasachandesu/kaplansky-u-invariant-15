import Tower
import Seed

/-!
# Anisotropy at every division stage
An isotropic vector would give a pair of elements of the even Clifford
algebra whose product vanishes. Reversion exchanges the two factors.
-/

namespace Kap15
open QuadraticMap CliffordAlgebra

theorem polar_zero_of_even_domain {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (q : QuadraticForm F V)
    (hd : NoZeroDivisors (even q)) (x : V) (hx : q x = 0) (y : V) :
    QuadraticMap.polar q x y = 0 := by
  let := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  let B := even.ι q
  have hp : B.bilin x y * B.bilin y x = 0 := by
    rw [B.contract_mid, B.contract, hx, map_zero, smul_zero]
  have turn (u v : V) (h : B.bilin u v = 0) : B.bilin v u = 0 := by
    have h' : ι q u * ι q v = 0 := congrArg Subtype.val h
    apply Subtype.ext
    change ι q v * ι q u = 0
    simpa only [CliffordAlgebra.reverse.map_mul, reverse_ι, map_zero] using
      congrArg (CliffordAlgebra.reverse (Q := q)) h'
  have hxy : B.bilin x y = 0 := (hd.eq_zero_or_eq_zero_of_mul_eq_zero hp).elim id (turn y x)
  have h1 : ι q x * ι q y = 0 := congrArg Subtype.val hxy
  have h2 : ι q y * ι q x = 0 := congrArg Subtype.val (turn x y hxy)
  apply (algebraMap F (CliffordAlgebra q)).injective
  rw [← ι_mul_ι_add_swap, h1, h2, add_zero, map_zero]

theorem anisotropic_of_even_domain {F : Type*} [Field F] [NeZero (2 : F)]
    {n : ℕ} (a : Fin n → F) (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (CliffordAlgebra.even (weightedSumSquares F a))) :
    ∀ x : Fin n → F, (∑ i, a i * x i ^ 2) = 0 → x = 0 := by
  intro x hx
  have hq : weightedSumSquares F a x = 0 := by
    simpa only [weightedSumSquares_apply, smul_eq_mul, _root_.sq] using hx
  funext i
  have hp := polar_zero_of_even_domain _ hd x hq (Pi.single i 1)
  have hval : QuadraticMap.polar (weightedSumSquares F a) x (Pi.single i 1) =
      2 * a i * x i := by
    simp only [QuadraticMap.polar, weightedSumSquares_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hval] at hp
  exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero two_ne_zero (ha i))

theorem generic_anisotropic (n : ℕ) :
    let R := MvPolynomial (Fin n) ℚ
    let K := FractionRing R
    let a : Fin n → K := fun j => algebraMap R K (MvPolynomial.X j)
    ∀ x : Fin n → K, (∑ j, a j * x j ^ 2) = 0 → x = 0 := by
  intro R K a
  refine anisotropic_of_even_domain a ?_ (Seed.generic_even_division n)
  intro j h
  exact MvPolynomial.X_ne_zero j
    (IsFractionRing.injective R K (h.trans (map_zero _).symm))

theorem generic_lower : ∃ (F : Type) (_ : Field F) (_ : Countable F) (_ : NeZero (2 : F))
    (a : Fin 15 → F), ∀ x : Fin 15 → F, (∑ j, a j * x j ^ 2) = 0 → x = 0 := by
  let R := MvPolynomial (Fin 15) ℚ
  let K := FractionRing R
  let : Countable R := countable_mvPolynomial_fin 15 ℚ
  exact ⟨K, inferInstance, countable_fractionRing R, inferInstance,
    fun i => algebraMap R K (MvPolynomial.X i), generic_anisotropic 15⟩

end Kap15
