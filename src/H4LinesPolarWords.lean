import H4EulerGroundEight
import H4EulerPolarColumns

/-! # 旗の二十列から外れる二重積と c⁶Q₂ の簡約 -/
noncomputable section
namespace H4.Stacks433.EulerGeometry.Polar
set_option maxHeartbeats 1200000

private theorem missing {S : Type} [CommRing S] (b : ℕ → S)
    (single : 4 * b 2 = 0)
    (two : 2 * b 2 * b 2 = 0) (six : 2 * b 2 * b 6 = 0)
    (eight : delta b^4 + delta b^3*b 2 + delta b^2*b 4 + delta b*b 6 + b 8 = 0) :
    b 1^6*b 2 = -(b 1^8 + b 1^4*b 4 + b 1^2*b 6 + b 8) := by
  have d : delta b ^ 2 = b 1 ^ 4 := by
    rw [delta]
    linear_combination (b 2 - b 1^2) * single
  have d4 : delta b ^ 4 = b 1 ^ 8 := by rw [show 4=2*2 by decide,pow_mul,d,← pow_mul]
  rw [d4,pow_succ (delta b) 2,d,delta] at eight
  linear_combination eight + b 1^4 * two + six

variable {R : Type} [Ring R] (a : ℕ → R)

open scoped IsMulCommutative in
theorem six_two (h : a 0 = 1) (comm : ∀ i j, Commute (a i) (a j))
    (high : ∀ n, 4 ≤ n → alternating a n = 0)
    (rank : ∀ j, 6 < j → Projective.chern a j = 0)
    (single : 4 * a 2 = 0)
    (double : ∀ i, 2 ≤ i → 2 * a 2 * a i = 0) :
    a 1^6*a 2 = -(a 1^8 + a 1^4*a 4 + a 1^2*a 6 + a 8) := by
  have := generated_comm a a comm comm comm
  let f := (EulerGeometry.generated a a).subtype
  let b := genLeft a a
  have v := rank_relations a h (comm 1 2) high (rank 7 (by decide)) (rank 8 (by decide))
  have eq : b 1^6*b 2 = -(b 1^8 + b 1^4*b 4 + b 1^2*b 6 + b 8) := by
    apply missing
    · apply (EulerGeometry.generated a a).subtype_injective
      rw [map_mul,map_ofNat,map_zero]
      exact single
    · apply (EulerGeometry.generated a a).subtype_injective
      rw [map_mul,map_mul,map_ofNat,map_zero]
      exact double 2 le_rfl
    · apply (EulerGeometry.generated a a).subtype_injective
      rw [map_mul,map_mul,map_ofNat,map_zero]
      exact double 6 (by decide)
    · apply (EulerGeometry.generated a a).subtype_injective
      simp only [delta,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
      exact v.2
  have z := congrArg f eq
  simp only [map_add,map_mul,map_pow,map_neg] at z
  exact z

theorem four_four (unit : a 0 = 1) (comm : ∀ i j, Commute (a i) (a j))
    (h : alternating a 8 = 0) :
    a 4 * a 4 = 2 * (a 1*a 7 + a 3*a 5 - a 2*a 6 - a 8) := by
  norm_num [alternating,Finset.sum_range_succ,unit] at h
  rw [(comm 7 1).eq,(comm 6 2).eq,(comm 5 3).eq] at h
  rw [← sub_eq_zero,← h]
  noncomm_ring

theorem pair_twos (h : 2*a 4 - 2*a 1*a 3 + a 2^2 = 0) (k : ℕ) :
    a 1^k*a 2*a 2 = 2 * (a 1^(k+1)*a 3 - a 1^k*a 4) := by
  rw [mul_assoc,← pow_two,eq_neg_of_add_eq_zero_right h]
  noncomm_ring

#print axioms six_two
#print axioms four_four
#print axioms pair_twos
end H4.Stacks433.EulerGeometry.Polar
end
