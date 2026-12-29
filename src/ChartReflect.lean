import LineChoice

/-!
# Lifting coefficient endomorphisms through quadrics and a free parameter

We refine the argument of Kap15.chart_embedding to record the image of
the standard coordinates when the diagonal itself stays fixed.
-/

namespace Kap15.Line
open scoped nonZeroDivisors
open Polynomial
variable {K : Type} [Field K]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H3.R1.H2.R1.H2.R1.lean#L1271-L1313 (via LTS Wiki)
-- Credit: @bigdegenenergy
theorem on_chart (j : K →+* K) {m : ℕ} {b : Fin (m+3) → K} (hj : ∀ i, j (b i) = b i) :
    ∃ p : Chart b →+* Chart b, (∀ z, p (algebraMap K (Chart b) z) =
        algebraMap K (Chart b) (j z)) ∧ ∀ i, p (Hilbert.standard b i) = Hilbert.standard b i := by
  let RF := ChartPoly K m
  let LF := ChartFrac K m
  let RG := ChartPoly K m
  let LG := ChartFrac K m
  let δK := radicand b
  have hmap_inj : Function.Injective (MvPolynomial.map (σ := Fin (m+1)) j) :=
    MvPolynomial.map_injective _ j.injective
  let r : LF →+* LG := IsFractionRing.map (j := MvPolynomial.map (σ := Fin (m+1)) j) hmap_inj
  have hr_map : ∀ p : RF, r (algebraMap RF LF p) = algebraMap RG LG (MvPolynomial.map j p) :=
    fun p => IsLocalization.map_eq (M := nonZeroDivisors RF) (T := nonZeroDivisors RG)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hmap_inj) p
  have hr_F : ∀ c : K, r (algebraMap K LF c) = algebraMap K LG (j c) := fun c => by
    have h1 : algebraMap K LF c = algebraMap RF LF (MvPolynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply K RF LF]; rfl
    rw [h1, hr_map, MvPolynomial.map_C]
    rw [IsScalarTower.algebraMap_apply K RG LG]; rfl
  have hr_δ : r δK = δK := by
    dsimp only [δK, radicand]
    rw [map_mul, map_neg, map_inv₀, map_add, map_sum, hr_F, hr_F, hj, hj]
    congr 2
    refine Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow, hr_F, hj, hr_map, MvPolynomial.map_X]
  let f : QuadraticAlgebra LF δK 0 →+* QuadraticAlgebra LG δK 0 :=
    { toFun := fun q => ⟨r q.re, r q.im⟩
      map_one' := by
        apply QuadraticAlgebra.ext
        · change r 1 = 1; exact map_one r
        · change r 0 = 0; exact map_zero r
      map_mul' := fun q1 q2 => by
        apply QuadraticAlgebra.ext
        · change r (q1 * q2).re = (⟨r q1.re, r q1.im⟩ * ⟨r q2.re, r q2.im⟩ : QuadraticAlgebra LG δK 0).re
          simp [QuadraticAlgebra.re_mul, hr_δ]
        · change r (q1 * q2).im = (⟨r q1.re, r q1.im⟩ * ⟨r q2.re, r q2.im⟩ : QuadraticAlgebra LG δK 0).im
          simp [QuadraticAlgebra.im_mul]
      map_zero' := by
        apply QuadraticAlgebra.ext
        · change r 0 = 0; exact map_zero r
        · change r 0 = 0; exact map_zero r
      map_add' := fun q1 q2 => by apply QuadraticAlgebra.ext <;> simp }
  refine ⟨f,fun c => ?_,fun i => ?_⟩
  · apply QuadraticAlgebra.ext
    · change r (algebraMap K LF c) = algebraMap K LG (j c)
      exact hr_F c
    · change r 0 = 0
      simp
  · induction i using Fin.lastCases with
    | last => rw [Hilbert.standard_last,map_one]
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        rw [Hilbert.standard_root]
        apply QuadraticAlgebra.ext
        · exact map_zero r
        · exact map_one r
      | cast i =>
        rw [Hilbert.standard_front]
        apply QuadraticAlgebra.ext
        · change r (algebraMap RF LF (MvPolynomial.X i)) = algebraMap RG LG (MvPolynomial.X i)
          rw [hr_map,MvPolynomial.map_X]
        · exact map_zero r

theorem on_rat (j : K →+* K) :
    ∃ p : RatFunc K →+* RatFunc K, (∀ z, p (algebraMap K _ z) =
        algebraMap K _ (j z)) ∧ p RatFunc.X = RatFunc.X := by
  have hi : Function.Injective (Polynomial.mapRingHom j) := Polynomial.map_injective j j.injective
  let p : RatFunc K →+* RatFunc K := IsFractionRing.map (j := Polynomial.mapRingHom j) hi
  have hp (q : K[X]) : p (algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (q.map j) :=
    IsLocalization.map_eq (M := K[X]⁰) (T := K[X]⁰)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hi) q
  refine ⟨p,fun z => ?_,?_⟩
  · have hc := hp (C z)
    rw [Polynomial.map_C] at hc
    exact hc
  · simpa only [RatFunc.algebraMap_X,Polynomial.map_X] using hp X

end Kap15.Line
#print axioms Kap15.Line.on_chart
#print axioms Kap15.Line.on_rat
