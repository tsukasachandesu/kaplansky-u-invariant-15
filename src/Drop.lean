import Volume
import Degree

/-!
# Which quadrics can reduce a division even Clifford algebra?

The starting form has 15 variables. A drop of its even Clifford index along
a 16-dimensional form gives a full anticommuting family in the old algebra,
so in particular the determinant of the new form must be a square.
-/

namespace Kap15.Drop
open Index
open scoped TensorProduct

variable {K : Type} [Field K]

noncomputable def weights (b : Fin 16 → K) : Fin 15 → K :=
  Fin.cons (-(b (Fin.castSucc (Fin.last 14)))⁻¹ * b (Fin.last 15))
    (fun i => -(b (Fin.castSucc (Fin.last 14)))⁻¹ * b i.castSucc.castSucc)

theorem weights_ne {b : Fin 16 → K} (hb : ∀ i, b i ≠ 0) : ∀ i, weights b i ≠ 0 := by
  have hn := neg_ne_zero.mpr (inv_ne_zero (hb (Fin.castSucc (Fin.last 14))))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [weights] using mul_ne_zero hn (hb (Fin.last 15))
  · simpa [weights] using mul_ne_zero hn (hb j.castSucc.castSucc)

theorem det_eq {b : Fin 16 → K} (hb : ∀ i, b i ≠ 0) :
    (∏ i, b i) = (-(∏ i, weights b i)) * (b (Fin.castSucc (Fin.last 14)) ^ 8)^2 := by
  rw [Fin.prod_univ_castSucc b, Fin.prod_univ_castSucc (fun i : Fin 15 => b i.castSucc),
    Fin.prod_univ_succ (weights b)]
  simp only [weights, Fin.cons_zero, Fin.cons_succ, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := hb (Fin.castSucc (Fin.last 14))
  field_simp

-- The tensor and radicand calculation here specializes the one used for
-- index preservation by @bigdegenenergy, now extracting the full frame.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R3.H3.R1.H2.lean (via LTS Wiki)
set_option maxHeartbeats 900000 in
theorem frame_of_drop [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) {b : Fin 16 → K}
    [hn : Fact (∀ r : Rat14 K, r ^ 2 ≠ rad b + 0 * r)]
    (drop : ¬ NoZeroDivisors (EvenAlg (fun i => algebraMap K (Quad b) (a i)))) :
    Frame (A := EvenAlg a) (weights b) := by
  let D := EvenAlg a
  let L := Rat14 K
  let Q := Quad b
  let d := b (Fin.castSucc (Fin.last 14))
  let e := -d⁻¹ * b (Fin.last 15)
  let c := fun i : Fin 14 => -d⁻¹ * b i.castSucc.castSucc
  obtain ⟨hfin, hr, _⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite K D := hfin
  let : NoZeroDivisors D := hd
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := K)
    (by change 0 < Module.finrank K (EvenAlg a); rw [hr]; decide)
  have hδ : rad b = algebraMap K L e + ∑ i : Fin 14,
      algebraMap K L (c i) * (algebraMap (Poly14 K) L (MvPolynomial.X i)) ^ 2 := by
    dsimp [rad, e, c, d, L]
    rw [mul_add, Finset.mul_sum, map_mul, map_neg, map_inv₀]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_neg, map_inv₀, mul_assoc]
  obtain ⟨hld, lift⟩ := mvPoly_pencil_induction 14 K D e c
  let : NoZeroDivisors (L ⊗[K] D) := hld
  have : Nontrivial (L ⊗[K] D) := Module.nontrivial_of_finrank_pos (R := L)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  let : IsDomain (L ⊗[K] D) := NoZeroDivisors.to_isDomain _
  let : DivisionRing (L ⊗[K] D) := divisionRingOfFiniteDimensional L (L ⊗[K] D)
  by_contra h
  have nosq : ∀ x : L ⊗[K] D, x * x ≠ algebraMap L (L ⊗[K] D) (rad b) := by
    intro x hx
    rw [hδ] at hx
    exact h (lift x hx)
  have : NoZeroDivisors (Q ⊗[L] (L ⊗[K] D)) :=
    (nosquare_iff_quadratic_tensor (rad b)).mpr nosq
  let iso := (cliffordEvenBaseChange (E := Q) a).trans (reassociate K L Q D)
  apply drop
  exact Function.Injective.noZeroDivisors iso iso.injective (map_zero _) (map_mul _)

theorem square_of_frame [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    {b : Fin 16 → K} (hb : ∀ i, b i ≠ 0) (hf : Frame (A := EvenAlg a) (weights b)) :
    IsSquare (∏ i, b i) := by
  obtain ⟨hfin, hr, hc⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite K (EvenAlg a) := hfin
  have : Nontrivial (EvenAlg a) := Module.nontrivial_of_finrank_pos (R := K)
    (by rw [hr]; decide)
  have hs := Volume.frame_discriminant (A := EvenAlg a) (by rw [hr]; decide) hc
    (weights_ne hb) hf
  rw [det_eq hb]
  exact hs.mul (IsSquare.sq _)

theorem square_of_drop [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) {b : Fin 16 → K} (hb : Aniso b)
    [hn : Fact (∀ r : Rat14 K, r ^ 2 ≠ rad b + 0 * r)]
    (drop : ¬ NoZeroDivisors (EvenAlg (fun i => algebraMap K (Quad b) (a i)))) :
    IsSquare (∏ i, b i) :=
  square_of_frame ha (anisotropic_coeff_ne_zero b hb) (frame_of_drop ha hd drop)

end Kap15.Drop
