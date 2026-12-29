import H4EulerPolarConvolution
import H4EulerRelation

/-!
# 直交関係を使った Whitney の漸化式

U(t) = Q(t)⁻¹ に Q(−t)Q(t) を掛けると Q(−t) が得られる。
積には 0 次と 2 次しか残らない。整数係数での式には偶性を使わない。
-/
noncomputable section
namespace H4.Stacks433.EulerGeometry.Polar
open PowerSeries
set_option maxHeartbeats 650000

variable {R : Type} [Ring R] (a : ℕ → R)

theorem mirror_product (h : a 0 = 1) (j : ℕ) :
    ∑ i ∈ Finset.range (j+1), alternating a i * Projective.chern a (j-i) =
      (-1)^j * a j := by
  let t := PowerSeries.mk fun i => (-1)^i * a i
  have q (n : ℕ) : coeff n (t * PowerSeries.mk a) = alternating a n := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [t,coeff_mk,mul_assoc,alternating,Nat.succ_eq_add_one]
  have e := congrArg (coeff j) (show (t * PowerSeries.mk a) * (PowerSeries.mk a).invOfUnit 1 = t by
    rw [mul_assoc,mul_invOfUnit _ _ (Projective.constant a h),mul_one])
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  simp only [q,Nat.succ_eq_add_one] at e
  exact e.trans (coeff_mk _ _)

def delta (a : ℕ → R) := a 1^2 - 2*a 2

theorem two_step (h : a 0 = 1) (comm : Commute (a 1) (a 2))
    (high : ∀ n, 4 ≤ n → alternating a n = 0) (n : ℕ) :
    Projective.chern a (n+2) = (-1)^(n+2)*a (n+2) + delta a * Projective.chern a n := by
  have e := mirror_product a h (n+2)
  have sub : ({0,2} : Finset ℕ) ⊆ Finset.range (n+2+1) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact Finset.mem_range.mpr (by omega)
  have h0 : alternating a 0 = 1 := by simp [alternating,h]
  have h2 : alternating a 2 = -delta a := by
    norm_num [alternating,Finset.sum_range_succ,h,delta]
    noncomm_ring
  rw [← Finset.sum_subset sub] at e
  · rw [Finset.sum_insert (by decide),Finset.sum_singleton,h0,h2,Nat.sub_zero,Nat.add_sub_cancel,
      one_mul,neg_mul,← sub_eq_add_neg] at e
    exact sub_eq_iff_eq_add.mp e
  intro i _ hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  suffices alternating a i = 0 by rw [this,zero_mul]
  rcases show i = 1 ∨ i = 3 ∨ 4 ≤ i by omega with rfl|rfl|hi
  · norm_num [alternating,Finset.sum_range_succ,h]
  · norm_num [alternating,Finset.sum_range_succ,h,comm.eq]

  exact high i hi

#print axioms mirror_product
#print axioms two_step

theorem rank_relations (h : a 0 = 1) (comm : Commute (a 1) (a 2))
    (high : ∀ n, 4 ≤ n → alternating a n = 0)
    (seven : Projective.chern a 7 = 0) (eight : Projective.chern a 8 = 0) :
    let d := delta a
    d^3*a 1 + d^2*a 3 + d*a 5 + a 7 = 0 ∧
    d^4 + d^3*a 2 + d^2*a 4 + d*a 6 + a 8 = 0 := by
  have w := two_step a h comm high
  have u := Projective.chern_zero a h
  have v : Projective.chern a 1 = -a 1 := by
    have s := Projective.convolution a h 1
    norm_num [Finset.sum_range_succ,h,u] at s
    exact eq_neg_of_add_eq_zero_right s
  have w2 := w 0
  have w3 := w 1
  have w4 := w 2
  have w5 := w 3
  have w6 := w 4
  have w7 := w 5
  have w8 := w 6
  norm_num only [Nat.reduceAdd,neg_one_pow_eq_pow_mod_two,Nat.reduceMod,pow_zero,
    pow_one,neg_one_mul,one_mul] at w2 w3 w4 w5 w6 w7 w8
  rw [seven,w5,w3,v] at w7
  rw [eight,w6,w4,w2,u] at w8
  dsimp only
  constructor
  · rw [← neg_eq_zero,w7]
    noncomm_ring
  · rw [w8]
    noncomm_ring

#print axioms rank_relations

section
variable {S : Type} [CommRing S]

private theorem reduce_eight (b : ℕ → S)
    (single : ∀ i, 2 ≤ i → 4 * b i = 0)
    (double : ∀ i, 2 ≤ i → 2 * b 2 * b i = 0)
    (seven : delta b^3*b 1 + delta b^2*b 3 + delta b*b 5 + b 7 = 0)
    (eight : delta b^4 + delta b^3*b 2 + delta b^2*b 4 + delta b*b 6 + b 8 = 0) :
    b 1^8 = b 1^5*b 3 + b 1^3*b 5 + b 1*b 7 + 2*(b 1^4*b 4 + b 1^2*b 6 + b 8) := by
  have d : delta b ^ 2 = b 1 ^ 4 := by
    rw [delta]
    linear_combination (b 2 - b 1^2) * single 2 le_rfl
  have d4 : delta b ^ 4 = b 1 ^ 8 := by rw [show 4=2*2 by decide,pow_mul,d,← pow_mul]
  rw [pow_succ (delta b) 2,d,delta] at seven
  rw [d4,pow_succ (delta b) 2,d,delta] at eight
  linear_combination 2 * eight - b 1 * seven
    - b 1^6 * single 2 le_rfl - b 1^4 * single 4 (by decide)
    - b 1^2 * single 6 (by decide) - single 8 (by decide)
    + 2*b 1^4 * double 2 le_rfl + 2 * double 6 (by decide)
    - b 1 * double 5 (by decide)

end

open scoped IsMulCommutative in
theorem eighth (h : a 0 = 1) (comm : ∀ i j, Commute (a i) (a j))
    (high : ∀ n, 4 ≤ n → alternating a n = 0)
    (rank : ∀ j, 6 < j → Projective.chern a j = 0)
    (single : ∀ i, 2 ≤ i → 4 * a i = 0)
    (double : ∀ i, 2 ≤ i → 2 * a 2 * a i = 0) :
    a 1^8 = a 1^5*a 3 + a 1^3*a 5 + a 1*a 7 + 2*(a 1^4*a 4 + a 1^2*a 6 + a 8) := by
  have := generated_comm a a comm comm comm
  let f := (EulerGeometry.generated a a).subtype
  let b := genLeft a a
  have v := rank_relations a h (comm 1 2) high (rank 7 (by decide)) (rank 8 (by decide))
  have eq : b 1^8 = b 1^5*b 3 + b 1^3*b 5 + b 1*b 7 + 2*(b 1^4*b 4 + b 1^2*b 6 + b 8) := by
    apply reduce_eight
    · intro i hi
      apply (EulerGeometry.generated a a).subtype_injective
      rw [map_mul,map_ofNat,map_zero]
      exact single i hi
    · intro i hi
      apply (EulerGeometry.generated a a).subtype_injective
      rw [map_mul,map_mul,map_ofNat,map_zero]
      exact double i hi
    · apply (EulerGeometry.generated a a).subtype_injective
      simp only [delta,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
      exact v.1
    · apply (EulerGeometry.generated a a).subtype_injective
      simp only [delta,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
      exact v.2
  have z := congrArg f eq
  simp only [map_add,map_mul,map_pow,map_ofNat] at z
  exact z

#print axioms eighth

end H4.Stacks433.EulerGeometry.Polar
end
