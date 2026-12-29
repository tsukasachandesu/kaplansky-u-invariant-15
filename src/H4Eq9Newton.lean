import H4Eq9Moments
import H4EulerNewton

/-! # 三次までの Newton 和を生成切断から直接読む -/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles
open H4.LM H4.LM.Bertini H4.Work.T06 H4.Stacks433.EulerGeometry
open scoped IsMulCommutative
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

section
variable {R : Type} [Ring R]

def powerSum (b : ℕ) (a v w : R) : R :=
  if b = 1 then a else if b = 2 then a^2 - 2*v else a^3 - 3*a*v + 3*w

theorem powerSum_add (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 3) (a v w l : R) (comm : Commute a l) :
    powerSum b (a+l) (v+l*a) (w+l*v) = powerSum b a v w + l^b := by
  interval_cases b <;> simp [powerSum] <;>
    simp only [pow_succ,pow_zero,one_mul,add_mul,mul_add,← mul_assoc,comm.eq,
      show ∀ x : R, x * a * l = x * l * a from fun x => by rw [mul_assoc,comm.eq,← mul_assoc]] <;>
    noncomm_ring
end

variable {k : Type} [Field k] [Infinite k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [QuasiCompact p]
    [AlgebraicGeometry.IsNoetherian X] (q : QuasiProjective p)
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (H : Line B.Y)
    {ι : Type} (M : ι → Line X) {r : ℕ}

theorem mixed_sum (c : Fiber.Fibers p B.f (frames H) r) (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 3)
    (ls : List ι) (d : ℕ) (eq : ls.length + d = r + 1) :
    powerSum b (mixed B H M ls d) (mixed B H M ls (d+1)) (mixed B H M ls (d+2)) =
      powerSum b (momAt 0 B H (r+1)) (momAt 0 B H (r+2)) (momAt 0 B H (r+3)) +
        (ls.map fun i => first (M i) q 0 ^ b).sum := by
  induction ls generalizing d with
  | nil =>
    rw [List.length_nil,zero_add] at eq
    subst d
    rw [mixed_nil,mixed_nil,mixed_nil,List.map_nil,List.sum_nil,add_zero (M := AddMonoid.End (CH X 0))]
  | cons i ls ih =>
    rw [List.length_cons] at eq
    have h := mixed_low q B H M c ls d (by omega)
    rw [if_pos (by omega)] at h
    rw [mixed_cons q,mixed_cons q,mixed_cons q,h,mul_one,powerSum_add b lo hi _ _ _ _
      (mixed_commute q B H M (M i) ls (d+1)).symm,ih (d+1) (by omega),List.map_cons,List.sum_cons]
    abel

/-- No division by 2 or 3, and no restriction to the fundamental class. -/
theorem powerSum_sections (c : Fiber.Fibers p B.f (frames H) r)
    (ls : List ι) (len : ls.length = r+1) (s : ι → Values B.Y)
    (hs : ∀ i, (Euler.factors B H M i).IsSection (s i))
    (cover : ∀ y, ∃ i ∈ ls, IsUnit (s i y)) (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 3) :
    powerSum b (momAt 0 B H (r+1)) (momAt 0 B H (r+2)) (momAt 0 B H (r+3)) =
      -(ls.map fun i => first (M i) q 0 ^ b).sum := by
  have h := mixed_sum q B H M c b lo hi ls 0 (by omega)
  rw [mixed_zero B H M ls s hs cover,mixed_zero B H M ls s hs cover,mixed_zero B H M ls s hs cover] at h
  apply eq_neg_of_add_eq_zero_left
  rw [← h]
  unfold powerSum
  split_ifs <;> noncomm_ring

#print axioms powerSum_add
#print axioms mixed_sum
#print axioms powerSum_sections
end H4.Stacks433.Eq9
end
