import DoubleFlag
import Volume

/-!
# The nine against ten step, algebraic part of §7

The volume of the nine generators now has positive square sign. Consequently
the negative determinant of the ten-form is a square in the drop case.
-/

namespace Kap15.Nine
open Index Volume
open scoped TensorProduct

variable {K : Type} [Field K]


noncomputable def weights (b : Fin 10 → K) : Fin 9 → K :=
  Fin.cons (-(b (Fin.castSucc (Fin.last 8)))⁻¹ * b (Fin.last 9))
    (fun i => -(b (Fin.castSucc (Fin.last 8)))⁻¹ * b i.castSucc.castSucc)

theorem weights_ne {b : Fin 10 → K} (hb : ∀ i, b i ≠ 0) : ∀ i, weights b i ≠ 0 := by
  have hn := neg_ne_zero.mpr (inv_ne_zero (hb (Fin.castSucc (Fin.last 8))))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [weights] using mul_ne_zero hn (hb (Fin.last 9))
  · simpa [weights] using mul_ne_zero hn (hb j.castSucc.castSucc)

theorem det_eq {b : Fin 10 → K} (hb : ∀ i, b i ≠ 0) :
    (∏ i, b i) = (-(∏ i, weights b i)) * (b (Fin.castSucc (Fin.last 8)) ^ 5)^2 := by
  rw [Fin.prod_univ_castSucc b, Fin.prod_univ_castSucc (fun i : Fin 9 => b i.castSucc),
    Fin.prod_univ_succ (weights b)]
  simp only [weights, Fin.cons_zero, Fin.cons_succ, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := hb (Fin.castSucc (Fin.last 8))
  field_simp

-- The tensor and radicand calculation here specializes the one used for
-- index preservation by @bigdegenenergy, now extracting the full frame.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R3.H3.R1.H2.lean (via LTS Wiki)
set_option maxHeartbeats 900000 in
theorem frame_of_drop [NeZero (2 : K)] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 4) a)) {b : Fin 10 → K}
    [hn : Fact (∀ r : ChartFrac K 7, r ^ 2 ≠ radicand (m := 7) b + 0 * r)]
    (drop : ¬ NoZeroDivisors (OddEven (n := 4) (fun i => algebraMap K (Chart (m := 7) b) (a i)))) :
    Frame (A := OddEven (n := 4) a) (weights b) := by
  let D := OddEven (n := 4) a
  let L := ChartFrac K 7
  let Q := Chart (m := 7) b
  let d := b (Fin.castSucc (Fin.last 8))
  let e := -d⁻¹ * b (Fin.last 9)
  let c := fun i : Fin 8 => -d⁻¹ * b i.castSucc.castSucc
  obtain ⟨hfin, hr, _⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  let : Module.Finite K D := hfin
  let : NoZeroDivisors D := hd
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := K)
    (by change 0 < Module.finrank K (OddEven (n := 4) a); rw [hr]; decide)
  have hδ : radicand (m := 7) b = algebraMap K L e + ∑ i : Fin 8,
      algebraMap K L (c i) * (algebraMap (ChartPoly K 7) L (MvPolynomial.X i)) ^ 2 := by
    dsimp [radicand, e, c, d, L]
    rw [mul_add, Finset.mul_sum, map_mul, map_neg, map_inv₀]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_neg, map_inv₀, mul_assoc]
  obtain ⟨hld, lift⟩ := mvPoly_pencil_induction 8 K D e c
  let : NoZeroDivisors (L ⊗[K] D) := hld
  have : Nontrivial (L ⊗[K] D) := Module.nontrivial_of_finrank_pos (R := L)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  let : IsDomain (L ⊗[K] D) := NoZeroDivisors.to_isDomain _
  let : DivisionRing (L ⊗[K] D) := divisionRingOfFiniteDimensional L (L ⊗[K] D)
  by_contra h
  have nosq : ∀ x : L ⊗[K] D, x * x ≠ algebraMap L (L ⊗[K] D) (radicand (m := 7) b) := by
    intro x hx
    rw [hδ] at hx
    exact h (lift x hx)
  have : NoZeroDivisors (Q ⊗[L] (L ⊗[K] D)) :=
    (nosquare_iff_quadratic_tensor (radicand (m := 7) b)).mpr nosq
  let iso := (cliffordEvenBaseChange (E := Q) a).trans (reassociate K L Q D)
  apply drop
  exact Function.Injective.noZeroDivisors iso iso.injective (map_zero _) (map_mul _)

variable {A : Type} [Ring A] [Algebra K A]

theorem full_subalgebra [NeZero (2 : K)] [Nontrivial A] [FiniteDimensional K A]
    {k : ℕ} (he : k % 2 = 0) (hd : Module.finrank K A = 2 ^ k)
    {w : Fin (k+1) → K} (nw : ∀ i, w i ≠ 0)
    {g : Fin (k+1) → A} (sq : ∀ i, g i * g i = algebraMap K A (w i))
    (anti : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (B : Subalgebra K A) (h : ∀ i, g i ∈ B) : ∀ x : A, x ∈ B := by
  have bound : 2 ^ k ≤ Module.finrank K B := by
    by_contra! small
    apply no_frame_below_pow (K := K) (A := B) (I := Fin k)
      (by simpa using he) (by simpa using small) (fun i => w i.succ) (fun i => nw _)
    refine ⟨fun i => ⟨g i.succ, h _⟩, ?_, ?_⟩
    · intro i
      rw [pow_two]
      exact Subtype.ext (sq _)
    · intro i j hij
      exact Subtype.ext (anti _ _ (fun h => hij (Fin.succ_injective _ h)))
  have top : B.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm B.toSubmodule.finrank_le (hd ▸ bound))
  intro x
  change x ∈ B.toSubmodule
  rw [top]
  exact Submodule.mem_top

theorem volume_square [NeZero (2 : K)] [Nontrivial A] [FiniteDimensional K A]
    (hA : Module.finrank K A = 2 ^ 8) (hc : ScalarCenter K A)
    {w : Fin 9 → K} (nw : ∀ i, w i ≠ 0) (hf : Frame (A := A) w) :
    IsSquare (∏ i, w i) := by
  obtain ⟨g, sq, anti⟩ := hf
  let l := (Finset.univ : Finset (Fin 9)).toList
  have nodup : l.Nodup := Finset.nodup_toList _
  have len : l.length = 9 := by simp [l]
  let z := (l.map g).prod
  have hz (i : Fin 9) : g i ∈ Subalgebra.centralizer K ({z} : Set A) := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro y (rfl : y = z)
    have count : l.countP (fun j => decide (j ≠ i)) = 8 := by
      have c := nodup.card_eq_countP (P := fun j => j ≠ i)
      simpa [l, Finset.filter_ne', Finset.card_erase_of_mem] using c.symm
    dsimp only [z]
    rw [move_letter g anti i l, count, show (8 : ℕ) = 2 * 4 by decide, pow_mul]
    simp
  have hcent : ∀ y, z * y = y * z := by
    intro y
    have hmem := full_subalgebra (k := 8) (by decide) hA nw sq anti _ hz y
    rw [Subalgebra.mem_centralizer_iff] at hmem
    exact hmem z (Set.mem_singleton _)
  obtain ⟨r, hr⟩ := hc _ hcent
  have h := volume_sq g w sq anti l nodup
  change (l.map g).prod = algebraMap K A r at hr
  rw [hr, ← map_mul, len, ← List.prod_toFinset w nodup, show l.toFinset = Finset.univ by
    simp [l], show Nat.choose 9 2 = 36 by decide, show (36 : ℕ) = 2*18 by decide,
    pow_mul] at h
  simp only [neg_sq, one_pow, one_mul] at h
  exact ⟨r, ((algebraMap K A).injective h).symm⟩

theorem signed_det [NeZero (2 : K)] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0)
    {b : Fin 10 → K} (hb : ∀ i, b i ≠ 0) (hf : Frame (A := OddEven (n := 4) a) (weights b)) :
    IsSquare (-(∏ i, b i)) := by
  obtain ⟨hfin, hr, hc⟩ := cliffordEven_finrank_and_center (n := 4) a ha
  have : Nontrivial (OddEven (n := 4) a) := Module.nontrivial_of_finrank_pos (R := K)
    (by rw [hr]; decide)
  have hs := volume_square (A := OddEven (n := 4) a) hr hc (weights_ne hb) hf
  rw [det_eq hb, neg_mul, neg_neg]
  exact hs.mul (IsSquare.sq _)

end Kap15.Nine
