import NormalSquare

/-! The right action preserves all the annihilators if the normal
is defined over the ground field. -/
noncomputable section
namespace Kap15.Hilbert.OddSection
open Module QuadraticMap Index CliffordKernel CliffordAlgebra
open scoped TensorProduct
attribute [local instance low] familyEndAlg familyEndTower
variable {K E : Type} [Field K] [CharZero K] [Field E] [Algebra K E]

theorem scalar_norm {m : ℕ} (a w : Fin (2*m+1) → K) :
    algebraMap K E (scale a * weightedSumSquares K a w) =
      scale (algebraMap K E ∘ a) *
        weightedSumSquares E (algebraMap K E ∘ a) (algebraMap K E ∘ w) := by
  simp only [scale,weightedSumSquares_apply,smul_eq_mul,map_sum,map_mul,
    map_pow,map_neg,map_one,map_prod,Function.comp_apply]

set_option maxHeartbeats 1100000 in
theorem normal_family_rep {m : ℕ} {a : Fin (2*m+1) → K} (ha : ∀ i, a i ≠ 0)
    {k : ℕ} (u : Fin k → Fin (2*m+1) → E) (li : LinearIndependent E u)
    (hz : ∀ j, (∑ i, algebraMap K E (a i) * (u j i) ^ 2) = 0)
    (ho : ∀ j l, j < l → (∑ i, algebraMap K E (a i) * u j i * u l i) = 0)
    (w : Fin (2*m+1) → K)
    (hperp : ∀ i, polar (weightedSumSquares E (algebraMap K E ∘ a))
      (u i) (algebraMap K E ∘ w) = 0) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module E V) (_ : FiniteDimensional E V),
      2 ^ k * finrank E V = 4 ^ m ∧ ∃ (ρ : OddEven a →ₐ[K] End E V) (J : End E V),
        J * J = algebraMap K (End E V) (scale a * weightedSumSquares K a w) ∧
        ∀ d, J * ρ d = ρ d * J := by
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
  obtain ⟨d,h₂,h₀⟩ := normal_letter hb (algebraMap K E ∘ w)
  have hs (x : C) (hx : x ∈ W) : x * d ∈ W := by
    intro i hi
    have he := hx i hi
    rw [ker_iff q t (u i) ht] at he ⊢
    change (x : CliffordAlgebra q) * (d : CliffordAlgebra q) * ι q (u i) = 0
    rw [mul_assoc,h₀ (u i) (hperp i),mul_neg,←mul_assoc,he,zero_mul,neg_zero]
  let J : End E W := (LinearMap.mulRight E d).restrict hs
  refine ⟨W,inferInstance,inferInstance,inferInstance,hw,(ρ.restrictScalars K).comp j,J,?_,?_⟩
  · apply LinearMap.ext;intro x;apply Subtype.ext
    change ((x : C) * d) * d = algebraMap K E (scale a * weightedSumSquares K a w) • (x : C)
    rw [mul_assoc,h₂,←Algebra.commutes,←Algebra.smul_def,scalar_norm]
    rfl
  intro y
  apply LinearMap.ext;intro x;apply Subtype.ext
  change j y * (x : C) * d = j y * ((x : C) * d)
  rw [mul_assoc]

end Kap15.Hilbert.OddSection
end
#print axioms Kap15.Hilbert.OddSection.normal_family_rep
