import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Minpoly.Field

/-! # Equations on the two charts of the closure of a field-valued point

The normalized coefficient can be anywhere, not necessarily at either end.
The result concerns the kernel before taking radicals or inverting the leading coefficient.
-/
noncomputable section
open Polynomial
open scoped nonZeroDivisors
namespace H4.LM.Corrected.Pencil.Equation
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {A L : Type} [CommRing A] [IsDomain A] [Field L]

/-- The actual equation for the specified variable and coefficient map. -/
def Defines (i : A →+* L) (a : L) (F : A[X]) : Prop :=
  RingHom.ker (eval₂RingHom i a) = Ideal.span {F}

variable {i : A →+* L} {a : L} {F G : A[X]}

omit [IsDomain A] in
theorem Defines.eval_iff (h : Defines i a F) (g : A[X]) : eval₂ i a g = 0 ↔ F ∣ g := by
  unfold Defines at h
  rw [← Ideal.mem_span_singleton, ← h, RingHom.mem_ker]
  rfl

/-- Reflect at the original degree even when the polynomial being tested vanishes at zero. -/
theorem Defines.inverse (h : Defines i a F) (ha : a ≠ 0) :
    Defines i a⁻¹ (reflect F.natDegree F) := by
  let := invertibleOfNonzero ha
  let := invertibleOfNonzero (inv_ne_zero ha)
  unfold Defines
  apply le_antisymm
  · intro g hg
    rw [Ideal.mem_span_singleton]
    by_cases hg0 : g = 0
    · rw [hg0]; exact dvd_zero _
    change eval₂ i a⁻¹ g = 0 at hg
    have hq : eval₂ i a (reflect g.natDegree g) = 0 := by
      simpa only [invOf_eq_inv, inv_inv] using
        (eval₂_reflect_eq_zero_iff i a⁻¹ _ g le_rfl).mpr hg
    obtain ⟨q,e⟩ := (h.eval_iff _).mp hq
    have hn : F * q ≠ 0 := by
      rw [← e]
      intro hz
      apply hg0
      simpa only [reflect_reflect, reflect_zero] using congrArg (reflect g.natDegree) hz
    have hd : F.natDegree + q.natDegree ≤ g.natDegree := by
      rw [← natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), ← e]
      exact natDegree_reflect_le.trans (max_le le_rfl le_rfl)
    refine ⟨reflect (g.natDegree - F.natDegree) q, ?_⟩
    rw [← reflect_mul F q le_rfl (show q.natDegree ≤ g.natDegree - F.natDegree by omega),
      Nat.add_sub_of_le (by omega), ← e, reflect_reflect]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, coe_eval₂RingHom]
    simpa only [invOf_eq_inv] using
      (eval₂_reflect_eq_zero_iff i a _ F le_rfl).mpr ((h.eval_iff F).mpr dvd_rfl)

/-- Reduce modulo the denominator. The coefficient `1` survives, so McCoy applies
    even when the quotient is not a domain. -/
theorem cancel_constant (j : ℕ) (hf : F.coeff j = 1) {b : A} (hb : b ≠ 0)
    (hd : F ∣ C b * G) : F ∣ G := by
  obtain ⟨H,e⟩ := hd
  let q := Ideal.Quotient.mk (Ideal.span ({b} : Set A))
  have hq : q b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by rfl))
  have hr : F.map q ∈ (A ⧸ Ideal.span ({b} : Set A))[X]⁰ := by
    apply mem_nonzeroDivisors_of_coeff_mem j
    rw [coeff_map, hf, map_one]
    exact one_mem _
  have hz : H ∈ RingHom.ker (mapRingHom q) := by
    apply (mem_nonZeroDivisors_iff.mp hr).1
    rw [coe_mapRingHom, ← Polynomial.map_mul, ← e, Polynomial.map_mul, map_C, hq, map_zero, zero_mul]
  unfold q at hz
  rw [ker_mapRingHom, Ideal.mk_ker, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at hz
  obtain ⟨u,rfl⟩ := hz
  refine ⟨u, mul_left_cancel₀ (C_ne_zero.mpr hb) ?_⟩
  exact e.trans (mul_left_comm _ _ _)

variable {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]

theorem descend_dvd (j : ℕ) (hf : F.coeff j = 1)
    (hd : F.map (algebraMap A K) ∣ G.map (algebraMap A K)) : F ∣ G := by
  obtain ⟨Q,e⟩ := hd
  obtain ⟨b,hb,hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) Q
  apply cancel_constant j hf (nonZeroDivisors.ne_zero hb)
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors A) Q, ?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective A K)
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, e, hq, Algebra.smul_def,
    Polynomial.algebraMap_apply, mul_left_comm]

variable [Algebra K L]

/-- A normalized coefficient row of the minimal polynomial cuts out exactly
    the prescribed point closure on both charts. No UFD hypothesis on `A`. -/
theorem minpoly_charts (j : ℕ) (hf : F.coeff j = 1) (ha : a ≠ 0)
    {c : K} (hc : c ≠ 0) (hm : F.map (algebraMap A K) = C c * minpoly K a) :
    let f := (algebraMap K L).comp (algebraMap A K)
    let n := (minpoly K a).natDegree
    F.natDegree = n ∧ Defines f a F ∧ Defines f a⁻¹ (reflect n F) := by
  intro f n
  have hn : F.natDegree = n := by
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective A K), hm, natDegree_C_mul hc]
  have h : Defines f a F := by
    unfold Defines
    apply le_antisymm
    · intro g hg
      rw [RingHom.mem_ker, coe_eval₂RingHom] at hg
      rw [Ideal.mem_span_singleton]
      apply descend_dvd (K := K) j hf
      rw [hm, C_mul_dvd hc]
      apply minpoly.dvd K a
      rw [aeval_def, eval₂_map]
      exact hg
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, coe_eval₂RingHom]
      unfold f
      rw [← eval₂_map, ← aeval_def, hm, map_mul, minpoly.aeval, mul_zero]
  exact ⟨hn,h,hn ▸ h.inverse ha⟩

#print axioms Defines.eval_iff
#print axioms Defines.inverse
#print axioms cancel_constant
#print axioms descend_dvd
#print axioms minpoly_charts
end H4.LM.Corrected.Pencil.Equation
end
