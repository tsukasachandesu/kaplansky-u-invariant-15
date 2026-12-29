import IsoRank
import PairLetters

/-! A totally isotropic family gives a small representation of the
original even Clifford algebra over the field of definition of the family. -/
noncomputable section
namespace Kap15.Hilbert.OddSection
open Module QuadraticMap Index CliffordKernel
open scoped TensorProduct

local instance (priority := low) familyEndAlg {R S M : Type}
    [Field R] [Field S] [Algebra R S] [AddCommGroup M] [Module S M] :
    Algebra R (End S M) := Algebra.compHom _ (algebraMap R S)

local instance (priority := low) familyEndTower {R S M : Type}
    [Field R] [Field S] [Algebra R S] [AddCommGroup M] [Module S M] :
    IsScalarTower R S (End S M) := IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {K E : Type} [Field K] [CharZero K] [Field E] [Algebra K E]

set_option maxHeartbeats 1100000 in
theorem family_rep {m : ℕ} {a : Fin (2*m+1) → K} (ha : ∀ i, a i ≠ 0)
    {k : ℕ} (u : Fin k → Fin (2*m+1) → E) (li : LinearIndependent E u)
    (hz : ∀ j, (∑ i, algebraMap K E (a i) * (u j i) ^ 2) = 0)
    (ho : ∀ j l, j < l → (∑ i, algebraMap K E (a i) * u j i * u l i) = 0) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module E V) (_ : FiniteDimensional E V),
      2 ^ k * finrank E V = 4 ^ m ∧ Nonempty (OddEven a →ₐ[K] End E V) := by
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) (algebraMap K E).injective
  let : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne _)
  let b := fun i => algebraMap K E (a i)
  have hb : ∀ i, b i ≠ 0 := fun i =>
    (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (ha i)
  let C := OddEven b
  obtain ⟨fin, hr, _⟩ := cliffordEven_finrank_and_center (n := m) b hb
  let : Module.Finite E C := fin
  let : Algebra K C := Algebra.compHom C (algebraMap K E)
  let : IsScalarTower K E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : OddEven a →ₐ[K] C :=
    ((cliffordEvenBaseChange (E := E) a).symm.toAlgHom.restrictScalars K).comp
      Algebra.TensorProduct.includeRight
  let q := weightedSumSquares E b
  let t : Fin (2*m+1) → E := Pi.single 0 1
  have ht : q t ≠ 0 := by simp [q, t, weightedSumSquares_apply, smul_eq_mul, Pi.single_apply, hb 0]
  have hu (i : Fin k) : q (u i) = 0 := by
    simpa only [q, b, weightedSumSquares_apply, smul_eq_mul, pow_two] using hz i
  have orth (r s : Fin k) (h : r < s) : polar q (u r) (u s) = 0 := by
    rw [show (0 : E) = 2 * ∑ i, b i * u r i * u s i by rw [show (∑ i, b i * u r i * u s i) = 0
      from ho r s h, mul_zero]]
    simp only [q, QuadraticMap.polar, weightedSumSquares_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    ring
  have pair (r s : Fin k) : polar q (u r) (u s) = 0 := by
    rcases lt_trichotomy r s with h | rfl | h
    · exact orth _ _ h
    · rw [polar_self, hu, smul_zero]
    · rw [polar_comm]; exact orth _ _ h
  let W := common q t u Finset.univ
  have hw : 2^k * finrank E W = 4 ^ m := by
    have hh := common_rank q t u (diagonal_nondegenerate b hb) ht li hu pair Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hh
    exact hh.trans hr
  let ρ := ActionRank.restrict (Algebra.lmul E C) W
    (fun d z hz => common_left q t u ht Finset.univ d z hz)
  exact ⟨W,inferInstance,inferInstance,inferInstance,hw,⟨(ρ.restrictScalars K).comp j⟩⟩

end Kap15.Hilbert.OddSection
end
#print axioms Kap15.Hilbert.OddSection.family_rep
