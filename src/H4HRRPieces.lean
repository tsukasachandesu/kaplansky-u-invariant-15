import H4HRRWeights
/-! # Homogeneous parts of the graded Chow ring in a single power series -/
noncomputable section
namespace H4.HRR
open PowerSeries
set_option maxHeartbeats 400000
open Finset
universe u v
namespace GradedComplete
variable {R : Type u} [Ring R] [Module ℚ R] (G : GradedComplete.{u,v} R)

def part (n : ℕ) : R →ₗ[ℚ] R where
  toFun a := G.single n (G.comp n a)
  map_add' a b := by
    apply G.ext
    intro m
    by_cases h : m = n
    · subst m
      rw [comp_single_self,map_add,map_add,comp_single_self,comp_single_self]
    · rw [map_add,map_add,comp_single_of_ne _ _ h,comp_single_of_ne _ _ h,
        comp_single_of_ne _ _ h,zero_add]
  map_smul' r a := by simp [single_smul]

theorem part_def (n : ℕ) (a : R) : G.part n a = G.single n (G.comp n a) := rfl

theorem comp_part (n : ℕ) (a : R) : G.comp n (G.part n a) = G.comp n a :=
  G.comp_single_self _ _

theorem hom_part (n : ℕ) (a : R) : G.IsHom n (G.part n a) := G.isHom_single _ _

theorem part_eq (n : ℕ) {a : R} (ha : G.IsHom n a) : G.part n a = a := by
  apply G.ext
  intro p
  by_cases h : p = n
  · subst p; exact G.comp_part n a
  rw [G.hom_part n a p h,ha p h]

theorem part_mul (n : ℕ) (a b : R) :
    G.part n (a*b) = ∑ i ∈ range (n+1), G.part i a * G.part (n-i) b := by
  apply G.ext
  intro p
  rw [map_sum]
  by_cases h : p = n
  · subst p
    rw [G.comp_part]
    exact G.comp_mul n a b
  rw [G.hom_part _ _ p h]
  symm
  refine sum_eq_zero fun i hi ↦ ?_
  rw [mem_range] at hi
  exact G.mul_hom _ _ _ _ (G.hom_part _ _) (G.hom_part _ _) p (by omega)

def series : R →+* R⟦X⟧ where
  toFun a := PowerSeries.mk fun n ↦ G.part n a
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    rw [coeff_mk, coeff_one]
    split
    · subst n; exact G.part_eq 0 G.comp_one
    · rw [part_def,G.comp_one _ (by assumption),single_zero]
  map_add' a b := by ext n; simp
  map_mul' a b := by
    ext n
    rw [coeff_mk, G.part_mul, coeff_mul]
    simp only [coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j ↦ G.part i a * G.part j b)]

theorem coeff_series (a : R) (n : ℕ) :
    coeff n (G.series a) = G.part n a := coeff_mk n (fun i ↦ G.part i a)

theorem series_smul (r : ℚ) (a : R) :
    G.series (r • a) = r • G.series a := by
  ext n
  rw [coeff_series, map_smul, coeff_smul, coeff_series]

theorem part_weight (w : ℕ → ℚ) (a : R) (n : ℕ) :
    G.part n (G.weight w a) = w n • G.part n a := by
  rw [part_def, comp_weight, single_smul, part_def]

theorem part_as_weight (a : R) (n : ℕ) :
    G.part n a = G.weight (fun i ↦ if i = n then 1 else 0) a := by
  apply G.ext
  intro i
  rw [comp_weight]
  by_cases h : i = n
  · subst i; simp [comp_part]
  · rw [if_neg h, zero_smul, G.hom_part _ _ _ h]

def scale (w : ℕ → ℚ) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun i ↦ w i • coeff i f

theorem coeff_scale (w : ℕ → ℚ) (f : R⟦X⟧) (n : ℕ) :
    coeff n (scale w f) = w n • coeff n f := by
  rw [scale, coeff_mk]

theorem series_weight (w : ℕ → ℚ) (a : R) :
    G.series (G.weight w a) = scale w (G.series a) := by
  ext n
  rw [coeff_series, part_weight, coeff_scale, coeff_series]

def exponential (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff n (∑ j ∈ range (n+1), ((j.factorial : ℚ)⁻¹) • f ^ j)

theorem series_gexp (a : R) :
    G.series (G.gexp a) = exponential (G.series a) := by
  ext n
  rw [exponential, coeff_mk, coeff_series, part_def, comp_gexp,
      ← part_def, ← coeff_series, map_sum]
  simp only [series_smul, map_pow]

def td (f : R⟦X⟧) : R⟦X⟧ := exponential (scale toddWeight f)

theorem series_toddOf (a : R) : G.series (G.toddOf a) = td (G.series a) := by
  rw [toddOf, series_gexp, series_weight, td]

#print axioms series_toddOf

end GradedComplete

end H4.HRR
end
