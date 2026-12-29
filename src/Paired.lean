import Gamma

/-!
# Two component maps for the even-dimensional form

The two off-diagonal entries of the Clifford representation give
paired linear maps on the full vector space, with the diagonal norm
as their product in either order.
-/

namespace Kap15.Hilbert
open Module QuadraticMap
variable {K D I : Type} [Field K] [Ring D] [Algebra K D]

theorem paired_sum (P Q : I → D) (h : ∀ i j, i ≠ j → P i*Q j + P j*Q i = 0)
    (s : Finset I) :
    (∑ i ∈ s, P i)*(∑ i ∈ s, Q i) = ∑ i ∈ s, P i*Q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,
      add_mul,mul_add,mul_add,ih]
    have hc : P i*(∑ j ∈ s, Q j) + (∑ j ∈ s, P j)*Q i = 0 := by
      rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j hj => h i j fun he => hi (he ▸ hj)
    rw [eq_neg_of_add_eq_zero_left hc]
    abel

def component [Fintype I] (P : I → D) : (I → K) →ₗ[K] D where
  toFun x := ∑ i, x i • P i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem paired_norm [Fintype I] {P Q : I → D} {c : K} {b : I → K}
    (hs : ∀ i, P i * Q i = algebraMap K D (c * b i))
    (h : ∀ i j, i ≠ j → P i*Q j + P j*Q i = 0) (x : I → K) :
    component P x * component Q x = algebraMap K D (c * weightedSumSquares K b x) := by
  change (∑ i, x i • P i) * (∑ i, x i • Q i) = _
  rw [paired_sum,weightedSumSquares_apply,Finset.mul_sum,map_sum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [smul_mul_smul_comm,hs,Algebra.smul_def,← map_mul,smul_eq_mul]
      congr 1
      ring
  · intro i j hij
    rw [smul_mul_smul_comm,smul_mul_smul_comm,mul_comm (x j),← smul_add,h _ _ hij,smul_zero]

variable {V : Type} [AddCommGroup V] [Module K V] {q : QuadraticForm K V}
  {P Q : V →ₗ[K] D} {c : K}

theorem paired_polar (h : ∀ x, P x * Q x = algebraMap K D (c * q x)) (x y : V) :
    P x * Q y + P y * Q x = algebraMap K D (c * polar q x y) := by
  rw [polar,mul_sub,mul_sub,map_sub,map_sub,← h,← h,← h,map_add,map_add,add_mul,mul_add,mul_add]
  abel

theorem paired_orth (h : ∀ x, Q x * P x = algebraMap K D (c*q x))
    {z x : V} (ho : polar q z x = 0) : Q z * P x = -(Q x * P z) := by
  apply eq_neg_of_add_eq_zero_left
  rw [paired_polar h,ho,mul_zero,map_zero]

theorem pair_product (hp : ∀ x, P x * Q x = algebraMap K D (c*q x))
    (hq : ∀ x, Q x * P x = algebraMap K D (c*q x))
    {z : V} (x y : V) (hy : polar q z y = 0) :
    P x * Q z * (P y * Q z) = -(P x * Q y) * algebraMap K D (c*q z) := by
  rw [mul_assoc,← mul_assoc (Q z),paired_orth hq hy,neg_mul,mul_neg,
    mul_assoc (Q y),hp,neg_mul,mul_assoc]

theorem pair_anti (hp : ∀ x, P x * Q x = algebraMap K D (c*q x))
    (hq : ∀ x, Q x * P x = algebraMap K D (c*q x))
    {z x y : V} (hx : polar q z x = 0) (hy : polar q z y = 0) :
    (P x * Q z) * (P y * Q z) + (P y * Q z) * (P x * Q z) =
      algebraMap K D (-(c * polar q x y) * (c*q z)) := by
  rw [pair_product hp hq x y hy,pair_product hp hq y x hx,← add_mul,
    ← neg_add,paired_polar hp,map_mul _ (-(c * polar q x y)),map_neg]

theorem pair_nil (hp : ∀ x, P x * Q x = algebraMap K D (c*q x))
    (hq : ∀ x, Q x * P x = algebraMap K D (c*q x))
    {z x : V} (hx : polar q z x = 0) (h : q x = 0) :
    (P x * Q z) * (P x * Q z) = 0 := by
  rw [pair_product hp hq x x hx,hp,h,mul_zero,map_zero,neg_zero,zero_mul]

end Kap15.Hilbert
