import H4Eq8McCoy

/-! # From the entries of a projective coefficient row to the two chart equations -/
noncomputable section
open Polynomial
namespace H4.LM.Corrected.Pencil.Equation
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {A K L : Type} [CommRing A] [Field K] [Field L] {n : ℕ}

def row (u : Fin (n+1) → A) : A[X] := ∑ i, C (u i) * X ^ (i : ℕ)

theorem row_coeff (u : Fin (n+1) → A) (j : Fin (n+1)) :
    (row u).coeff j = u j := by
  rw [row, finsetSum_coeff]
  simp [Fin.val_inj]

theorem map_row (f : A →+* K) (m : K[X]) (c : K)
    (u : Fin (m.natDegree+1) → A) (h : ∀ i, f (u i) = c * m.coeff i) :
    (row u).map f = C c * m := by
  rw [row, Polynomial.map_sum]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, h, map_mul, mul_assoc]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => C (m.coeff i) * X ^ i),
    ← as_sum_range_C_mul_X_pow]

variable [IsDomain A] [Algebra A K] [IsFractionRing A K] [Algebra K L]

/-- The pivot is arbitrary. Dividing by the constant term over the fraction field
    gives the same rational function for every choice of pivot. -/
theorem normalized_charts {a : L} (hi : IsIntegral K a) (ha : a ≠ 0)
    (u : Fin ((minpoly K a).natDegree+1) → A) (j : Fin ((minpoly K a).natDegree+1))
    (hj : u j = 1) {c : K} (h : ∀ i, algebraMap A K (u i) = c * (minpoly K a).coeff i) :
    let f := (algebraMap K L).comp (algebraMap A K)
    let m := minpoly K a
    let F := row u
    F.natDegree = m.natDegree ∧ F.coeff 0 ≠ 0 ∧ Defines f a F ∧
      Defines f a⁻¹ (reflect m.natDegree F) ∧
      F.map (algebraMap A K) = C (algebraMap A K (F.coeff 0)) * (C (m.coeff 0)⁻¹ * m) := by
  intro f m F
  have hc : c ≠ 0 := by
    intro hz
    have e := h j
    rw [hj, map_one, hz, zero_mul] at e
    exact one_ne_zero e
  have hm : F.map (algebraMap A K) = C c * m := map_row _ _ _ _ h
  have hf : F.coeff j = 1 := (row_coeff u j).trans hj
  obtain ⟨hn,h₁,h₂⟩ := minpoly_charts j.val hf ha hc hm
  have h0 : m.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hi ha
  have e : algebraMap A K (F.coeff 0) = c * m.coeff 0 := by
    rw [← coeff_map, hm, coeff_C_mul]
  refine ⟨hn,?_,h₁,h₂,?_⟩
  · intro hz
    rw [hz, map_zero] at e
    exact mul_ne_zero hc h0 e.symm
  · rw [hm, e, ← mul_assoc, ← map_mul, mul_assoc, mul_inv_cancel₀ h0, mul_one]

#print axioms row_coeff
#print axioms map_row
#print axioms normalized_charts
end H4.LM.Corrected.Pencil.Equation
end
