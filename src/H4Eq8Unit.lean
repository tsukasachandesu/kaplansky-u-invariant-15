import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # The moving unit at an exceptional prime

Cancel in the ambient local domain, not in the residue field where both functions vanish.
The generator of the maximal ideal need not be an eigenvector.
-/
noncomputable section
open IsLocalRing
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    {e b t : R} (he : maximalIdeal R = Ideal.span {e})

include he in
private theorem split_nonunit {a : R} (ha : a ≠ 0) (hu : ¬IsUnit a) :
    ∃ (r : ℕ) (u : Rˣ), 0 < r ∧ a = e ^ r * (u : R) := by
  have hn : e ∈ maximalIdeal R := by rw [he]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨r, u, nd, h⟩ := WfDvdMonoid.max_power_factor' ha (show ¬IsUnit e from hn)
  have hunit : IsUnit u := by
    by_contra bad
    apply nd
    rw [← Ideal.mem_span_singleton, ← he]
    exact bad
  refine ⟨r, hunit.unit, Nat.pos_of_ne_zero ?_, h⟩
  rintro rfl
  rw [pow_zero, one_mul] at h
  exact hu (h.symm ▸ hunit)

include he in
/-- Two nonzero elements vanishing at a principal prime yield a ratio of powers
which is a unit, without choosing a discrete valuation. -/
theorem unit_ratio (hb : b ≠ 0) (hb' : ¬IsUnit b) (ht : t ≠ 0) (ht' : ¬IsUnit t) :
    ∃ (r s : ℕ) (w : Rˣ), 0 < r ∧ 0 < s ∧ t ^ r = b ^ s * (w : R) := by
  obtain ⟨r, u, hr, hu⟩ := split_nonunit he hb hb'
  obtain ⟨s, v, hs, hv⟩ := split_nonunit he ht ht'
  refine ⟨r, s, v ^ r / u ^ s, hr, hs, ?_⟩
  rw [hv, hu, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm s r, mul_assoc]
  congr 1
  change ((v ^ r : Rˣ) : R) = ((u ^ s * (v ^ r / u ^ s) : Rˣ) : R)
  rw [mul_div_cancel]

include he in
/-- The lift of the scaling of `t` moves a unit with strictly positive weight. -/
theorem moving_unit (hb : b ≠ 0) (hb' : ¬IsUnit b) (ht : t ≠ 0) (ht' : ¬IsUnit t)
    (f : R →+* R) (hf : f b = b) {n : ℕ} (hn : 0 < n) (hs : f t = 2 ^ n * t) :
    ∃ (m : ℕ) (w : Rˣ), 0 < m ∧ f w = 2 ^ m * (w : R) := by
  obtain ⟨r, s, w, hr, _, hw⟩ := unit_ratio he hb hb' ht ht'
  refine ⟨n * r, w, Nat.mul_pos hn hr, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero s hb)
  calc
    _ = f (b ^ s * w) := by rw [map_mul, map_pow, hf]
    _ = _ := by rw [← hw, map_pow, hs, mul_pow, hw, ← pow_mul, mul_left_comm]

include he in
/-- The residue action is not the identity in characteristic zero. -/
theorem moving_residue {K : Type} [Field K] [CharZero K] (π : R →+* K)
    (hb : b ≠ 0) (hb' : ¬IsUnit b) (ht : t ≠ 0) (ht' : ¬IsUnit t)
    (f : R →+* R) (hf : f b = b) {n : ℕ} (hn : 0 < n) (hs : f t = 2 ^ n * t)
    (ρ : K →+* K) (comm : ∀ a, ρ (π a) = π (f a)) :
    ∃ (m : ℕ) (x : K), 0 < m ∧ x ≠ 0 ∧ ρ x = 2 ^ m * x ∧ ρ x ≠ x := by
  obtain ⟨m, w, hm, hw⟩ := moving_unit he hb hb' ht ht' f hf hn hs
  have ne := (w.isUnit.map π).ne_zero
  have eq : ρ (π w) = 2 ^ m * π w := by rw [comm, hw, map_mul, map_pow, map_ofNat]
  refine ⟨m, π w, hm, ne, eq, ?_⟩
  intro h
  have bad : (2 : K) ^ m = 1 := mul_right_cancel₀ ne (eq.symm.trans (h.trans (one_mul _).symm))
  have lt : 1 < (2 : ℕ) ^ m := one_lt_pow₀ (by decide) hm.ne'
  exact lt.ne' (by exact_mod_cast bad)

#print axioms unit_ratio
#print axioms moving_unit
#print axioms moving_residue

end H4.LM.Corrected.Pencil.Deformation
end
