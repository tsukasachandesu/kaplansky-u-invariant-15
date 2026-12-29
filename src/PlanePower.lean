import IsoRank

/-!
# Divisibility of the relative degree by the size of an isotropic family

The theorem works for any number of vectors. At a quadratic extension,
even the matrix alternative rules out three independent isotropic vectors
that are pairwise orthogonal.
-/

namespace Kap15
open Module QuadraticMap Index CliffordKernel
open scoped TensorProduct
variable {K E : Type} [Field K] [NeZero (2 : K)] [Field E] [Algebra K E]
  [FiniteDimensional K E] {a : Fin 15 → K}

theorem ResidueIndex.cancel_rank (n m d : ℕ) (h : n * d = 16384)
    (hdiv : 8192 ∣ m * d) :
    n ∣ 2 * m ∧ (16384 ∣ m * d → n ∣ m) := by
  constructor
  · have h' : 8192 * n ∣ 8192 * (2 * m) := by
      convert Nat.mul_dvd_mul_right hdiv n using 1
      symm
      calc m * d * n = n * d * m := by ring
           _ = 8192 * (2 * m) := by rw [h]; ring
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8192)).mp h'
  · intro hd
    have h' : 16384 * n ∣ 16384 * m := by
      convert Nat.mul_dvd_mul_right hd n using 1
      symm
      calc m * d * n = n * d * m := by ring
           _ = 16384 * m := by rw [h]
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 16384)).mp h'

set_option maxHeartbeats 1100000 in
theorem plane_power (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    {k : ℕ} (u : Fin k → Fin 15 → E) (li : LinearIndependent E u)
    (hz : ∀ j, (∑ i, algebraMap K E (a i) * (u j i) ^ 2) = 0)
    (ho : ∀ j l, j < l → (∑ i, algebraMap K E (a i) * u j i * u l i) = 0) :
    2 ^ k ∣ 2 * finrank K E ∧
      (NoZeroDivisors (EvenAlg a) → 2 ^ k ∣ finrank K E) := by
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) (algebraMap K E).injective
  let : Invertible (2 : E) := invertibleOfNonzero (NeZero.ne _)
  let b := fun i => algebraMap K E (a i)
  have hb : ∀ i, b i ≠ 0 := fun i =>
    (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (ha i)
  let C := EvenAlg b
  obtain ⟨fin, hr, _⟩ := cliffordEven_finrank_and_center (n := 7) b hb
  let : Module.Finite E C := fin
  let : Algebra K C := Algebra.compHom C (algebraMap K E)
  let : IsScalarTower K E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : EvenAlg a →ₐ[K] C :=
    ((cliffordEvenBaseChange (E := E) a).symm.toAlgHom.restrictScalars K).comp
      Algebra.TensorProduct.includeRight
  let q := weightedSumSquares E b
  let t : Fin 15 → E := Pi.single 0 1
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
  have hw : 2^k * finrank E W = 16384 := by
    have hh := common_rank q t u (diagonal_nondegenerate b hb) ht li hu pair Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hh
    exact hh.trans hr
  let W' := W.restrictScalars K
  let ρ := ActionRank.restrict ((Algebra.lmul K C).comp j) W'
    (fun d z hz => common_left q t u ht Finset.univ (j d) z hz)
  have : Module.Finite K C := Module.Finite.trans E C
  have hd : finrank K W' = finrank K E * finrank E W :=
    (Module.finrank_mul_finrank K E W).symm
  obtain ⟨h₂,h₄⟩ := ResidueIndex.rank_of_rep ha hi ρ
  rw [hd] at h₂ h₄
  obtain ⟨d₂,d₄⟩ := ResidueIndex.cancel_rank _ _ _ hw h₂
  exact ⟨d₂, fun h => d₄ (h₄ h)⟩

theorem no_three_plane (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a) (hd : finrank K E = 2)
    {x y z : Fin 15 → E} (li : LinearIndependent E ![x,y,z])
    (hx : (∑ i, algebraMap K E (a i) * x i ^ 2) = 0)
    (hy : (∑ i, algebraMap K E (a i) * y i ^ 2) = 0)
    (hz : (∑ i, algebraMap K E (a i) * z i ^ 2) = 0)
    (hxy : (∑ i, algebraMap K E (a i) * x i * y i) = 0)
    (hxz : (∑ i, algebraMap K E (a i) * x i * z i) = 0)
    (hyz : (∑ i, algebraMap K E (a i) * y i * z i) = 0) : False := by
  have hnot : ¬ (2:ℕ)^3 ∣ 2 * finrank K E := by rw [hd]; decide
  refine hnot (plane_power ha hi ![x,y,z] li ?_ ?_).1
  · intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  · intro j l h
    fin_cases j <;> fin_cases l <;>
      first | exact hxy | exact hxz | exact hyz | exfalso; revert h; decide

end Kap15
