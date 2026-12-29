import Degree
import Index
import QuadSteps

/-!
# Arbitrary intermediate forms in the two flag extensions

The chart of a nonsingular form of dimension m+3 is a quadratic extension
of a rational function field in m+1 variables. It works even if the form
was already isotropic.
-/

namespace Kap15
open scoped TensorProduct
open Index

abbrev ChartPoly (K : Type) [Field K] (m : ℕ) := MvPolynomial (Fin (m+1)) K
abbrev ChartFrac (K : Type) [Field K] (m : ℕ) := FractionRing (ChartPoly K m)

variable {K : Type} [Field K] {m r : ℕ}

noncomputable def radicand (b : Fin (m+3) → K) : ChartFrac K m :=
  -(algebraMap K (ChartFrac K m) (b (Fin.castSucc (Fin.last (m+1)))))⁻¹ *
    (algebraMap K (ChartFrac K m) (b (Fin.last (m+2))) +
    ∑ i : Fin (m+1), algebraMap K (ChartFrac K m) (b i.castSucc.castSucc) *
      (algebraMap (ChartPoly K m) (ChartFrac K m) (MvPolynomial.X i)) ^ 2)

abbrev Chart (b : Fin (m+3) → K) := QuadraticAlgebra (ChartFrac K m) (radicand b) 0

theorem chart_field [NeZero (2 : K)] (b : Fin (m+3) → K) (hb : ∀ i, b i ≠ 0) :
    Fact (∀ t : ChartFrac K m, t ^ 2 ≠ radicand b + 0 * t) :=
  ⟨quadric_radicand_not_sq_gen m b hb⟩

variable {A : Type} [Ring A] [Algebra K A]

theorem no_long_frame [NeZero (2 : K)] [Nontrivial A] [FiniteDimensional K A]
    (hr : Module.finrank K A = 4 ^ r) (hm : 2 * r ≤ m)
    (c : Fin (m+2) → K) (hc : ∀ i, c i ≠ 0) : ¬ Frame (A := A) c := by
  rintro ⟨g, hs, ha⟩
  let u : Fin (2*r+2) ↪ Fin (m+2) := Fin.castLEEmb (by omega)
  have hbound : Module.finrank K A < 2 ^ Fintype.card (Fin (2*r+2)) := by
    rw [hr, Fintype.card_fin, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply no_frame_below_pow (K := K) (A := A) (I := Fin (2*r+2))
    (by rw [Fintype.card_fin]; omega) hbound (fun i => c (u i)) (fun i => hc _)
  exact ⟨fun i => g (u i), fun i => by simpa [_root_.sq] using hs (u i),
    fun i j hij => ha _ _ (u.injective.ne hij)⟩

set_option maxHeartbeats 1000000 in
theorem large_chart_domain [NeZero (2 : K)] [Nontrivial A] [FiniteDimensional K A]
    [NoZeroDivisors A] (hr : Module.finrank K A = 4 ^ r)
    (b : Fin (m+3) → K) (hb : ∀ i, b i ≠ 0) (hm : 2*r ≤ m) :
    NoZeroDivisors (Chart b ⊗[K] A) := by
  let R := ChartPoly K m
  let L := ChartFrac K m
  let i₁ := Fin.castSucc (Fin.last (m+1))
  let i₂ := Fin.last (m+2)
  let a : K := -(b i₁)⁻¹ * b i₂
  let c : Fin (m+1) → K := fun i => -(b i₁)⁻¹ * b i.castSucc.castSucc
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb i₁))) (hb i₂)
  have hc : ∀ i, c i ≠ 0 := fun _ => mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb i₁))) (hb _)
  have hn : ∀ i, (Fin.cons a c : Fin (m+2) → K) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa using hc j
  have hδ : radicand b = algebraMap K L a + ∑ i : Fin (m+1),
      algebraMap K L (c i) * (algebraMap R L (MvPolynomial.X i)) ^ 2 := by
    dsimp [radicand, a, c, i₁, i₂, R, L]
    rw [mul_add, Finset.mul_sum, map_mul, map_neg, map_inv₀]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_neg, map_inv₀, mul_assoc]
  obtain ⟨hd, hdesc⟩ := mvPoly_pencil_induction (m+1) K A a c
  have hdim : Module.finrank L (L ⊗[K] A) = 4 ^ r := by
    rw [Module.finrank_baseChange, hr]
  haveI : Nontrivial (L ⊗[K] A) :=
    Module.nontrivial_of_finrank_pos (R := L) (by rw [hdim]; positivity)
  letI : IsDomain (L ⊗[K] A) := NoZeroDivisors.to_isDomain _
  letI : DivisionRing (L ⊗[K] A) := divisionRingOfFiniteDimensional L (L ⊗[K] A)
  have hno : ∀ x : L ⊗[K] A, x * x ≠ algebraMap L (L ⊗[K] A) (radicand b) := by
    intro x hx
    rw [hδ] at hx
    exact no_long_frame hr hm (Fin.cons a c) hn (hdesc x hx)
  have hfield := chart_field b hb
  haveI : NoZeroDivisors (Chart b ⊗[L] (L ⊗[K] A)) :=
    (nosquare_iff_quadratic_tensor (radicand b)).mpr hno
  let e := reassociate K L (Chart b) A
  exact Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _)

end Kap15
