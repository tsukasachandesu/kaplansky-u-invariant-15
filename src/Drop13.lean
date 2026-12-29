import Extension

/-! The dimension thirteen version of the local Clifford frame argument in
tmp/kap15-mod8/Drop.lean. The same normalized frame is used in the two flags. -/

namespace Kap15.Drop13
open Index
open scoped TensorProduct

variable {K : Type} [Field K]

noncomputable def weights (b : Fin 14 → K) : Fin 13 → K :=
  Fin.cons (-(b (Fin.castSucc (Fin.last 12)))⁻¹ * b (Fin.last 13))
    (fun i => -(b (Fin.castSucc (Fin.last 12)))⁻¹ * b i.castSucc.castSucc)

theorem weights_ne {b : Fin 14 → K} (hb : ∀ i, b i ≠ 0) : ∀ i, weights b i ≠ 0 := by
  have hn := neg_ne_zero.mpr (inv_ne_zero (hb (Fin.castSucc (Fin.last 12))))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [weights] using mul_ne_zero hn (hb (Fin.last 13))
  · simpa [weights] using mul_ne_zero hn (hb j.castSucc.castSucc)

-- The tensor and radicand calculation here specializes the one used for
-- index preservation by @bigdegenenergy, now extracting the full frame.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R3.H3.R1.H2.lean (via LTS Wiki)
set_option maxHeartbeats 900000 in
theorem frame_of_drop [NeZero (2 : K)] {a : Fin 13 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a)) {b : Fin 14 → K}
    [hn : Fact (∀ r : ChartFrac K 11, r ^ 2 ≠ radicand (m := 11) b + 0 * r)]
    (drop : ¬ NoZeroDivisors (OddEven (n := 6) (fun i => algebraMap K (Chart (m := 11) b) (a i)))) :
    Frame (A := OddEven (n := 6) a) (weights b) := by
  let D := OddEven (n := 6) a
  let L := ChartFrac K 11
  let Q := Chart (m := 11) b
  let d := b (Fin.castSucc (Fin.last 12))
  let e := -d⁻¹ * b (Fin.last 13)
  let c := fun i : Fin 12 => -d⁻¹ * b i.castSucc.castSucc
  obtain ⟨hfin, hr, _⟩ := cliffordEven_finrank_and_center (n := 6) a ha
  let : Module.Finite K D := hfin
  let : NoZeroDivisors D := hd
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := K)
    (by change 0 < Module.finrank K (OddEven (n := 6) a); rw [hr]; decide)
  have hδ : radicand (m := 11) b = algebraMap K L e + ∑ i : Fin 12,
      algebraMap K L (c i) * (algebraMap (ChartPoly K 11) L (MvPolynomial.X i)) ^ 2 := by
    dsimp [radicand, e, c, d, L]
    rw [mul_add, Finset.mul_sum, map_mul, map_neg, map_inv₀]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_neg, map_inv₀, mul_assoc]
  obtain ⟨hld, lift⟩ := mvPoly_pencil_induction 12 K D e c
  let : NoZeroDivisors (L ⊗[K] D) := hld
  have : Nontrivial (L ⊗[K] D) := Module.nontrivial_of_finrank_pos (R := L)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  let : IsDomain (L ⊗[K] D) := NoZeroDivisors.to_isDomain _
  let : DivisionRing (L ⊗[K] D) := divisionRingOfFiniteDimensional L (L ⊗[K] D)
  by_contra h
  have nosq : ∀ x : L ⊗[K] D, x * x ≠ algebraMap L (L ⊗[K] D) (radicand (m := 11) b) := by
    intro x hx
    rw [hδ] at hx
    exact h (lift x hx)
  have : NoZeroDivisors (Q ⊗[L] (L ⊗[K] D)) :=
    (nosquare_iff_quadratic_tensor (radicand (m := 11) b)).mpr nosq
  let iso := (cliffordEvenBaseChange (E := Q) a).trans (reassociate K L Q D)
  apply drop
  exact Function.Injective.noZeroDivisors iso iso.injective (map_zero _) (map_mul _)

end Kap15.Drop13
