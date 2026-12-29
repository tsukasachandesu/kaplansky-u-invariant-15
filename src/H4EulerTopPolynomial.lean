import H4EulerTopRules
import H4EulerGroundEight

/-! # 直交積と逆級数から最高次数の関係を取り出す -/
noncomputable section
namespace H4.Stacks433.Two.Ground.TopNumbers
set_option maxHeartbeats 600000
open H4.Stacks433.EulerGeometry

def monomial {R : Type} [Ring R] (q : ℕ → R) (m : Expo) : R :=
  q 8^m.h * (q 7^m.g * (q 6^m.f * (q 5^m.e * (q 4^m.d * (q 3^m.c * (q 2^m.b * q 1^m.a))))))

def polynomial {R : Type} [Ring R] (q : ℕ → R) : List (ℤ × Expo) → R
  | [] => 0
  | z :: t => z.1 * monomial q z.2 + polynomial q t

section
variable {R : Type} [CommRing R] (q : ℕ → R)

theorem monomial_add (v w : Expo) :
    monomial q (v+w) = monomial q v * monomial q w := by
  change monomial q ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d,v.e+w.e,v.f+w.f,v.g+w.g,v.h+w.h⟩ = _
  simp only [monomial,pow_add]
  ac_rfl

theorem evaluate (L : R →+ ℤ) (w : Expo) (l : List (ℤ × Expo)) :
    pairing (fun m => L (monomial q m)) w l = L (monomial q w * polynomial q l) := by
  induction l with
  | nil =>
    change 0 = L (monomial q w * 0)
    rw [mul_zero,map_zero]
  | cons z l ih =>
    obtain ⟨c,m⟩ := z
    change c * L (monomial q (w+m)) + pairing (fun e => L (monomial q e)) w l = _
    rw [polynomial,mul_add,map_add,ih,monomial_add]
    dsimp only
    rw [mul_left_comm (monomial q w) (c:R),← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,Int.cast_id]

theorem polynomial_zero (u : q 0 = 1) (stop : ∀ i, 9 ≤ i → q i = 0)
    (orth : ∀ i, 4 ≤ i → Polar.alternating q i = 0)
    (rank : let d := Polar.delta q
            d ^ 3 * q 1 + d ^ 2 * q 3 + d * q 5 + q 7 = 0 ∧
            d ^ 4 + d ^ 3 * q 2 + d ^ 2 * q 4 + d * q 6 + q 8 = 0)
    (r : Rule) : polynomial q (terms r) = 0 := by
  have st := stop
  have e9 := st 9 le_rfl
  have e10 := st 10 (by decide)
  have e11 := st 11 (by decide)
  have e12 := st 12 (by decide)
  have e13 := st 13 (by decide)
  have e14 := st 14 (by decide)
  have e15 := st 15 (by decide)
  have e16 := st 16 (by decide)
  cases r <;> norm_num [terms,polynomial,monomial]
  · have h := orth 4 (by decide)
    norm_num [Polar.alternating,Finset.sum_range_succ,u] at h
    linear_combination h
  · have h := orth 6 (by decide)
    norm_num [Polar.alternating,Finset.sum_range_succ,u] at h
    linear_combination -h
  · have h := orth 8 (by decide)
    norm_num [Polar.alternating,Finset.sum_range_succ,u] at h
    linear_combination h
  · have h := orth 10 (by decide)
    norm_num [Polar.alternating,Finset.sum_range_succ,u,e9,e10] at h
    linear_combination -h
  · have h := orth 12 (by decide)
    norm_num [Polar.alternating,Finset.sum_range_succ,u,e9,e10,e11,e12] at h
    linear_combination h
  · have h := orth 14 (by decide)
    norm_num [Polar.alternating,Finset.sum_range_succ,u,e9,e10,e11,e12,e13,e14] at h
    linear_combination -h
  · have h := orth 16 (by decide)
    norm_num [Polar.alternating,Finset.sum_range_succ,u,e9,e10,e11,e12,e13,e14,e15,e16] at h
    linear_combination h
  · unfold Polar.delta at rank
    linear_combination rank.1
  · unfold Polar.delta at rank
    linear_combination rank.2

end

#print axioms polynomial_zero

end H4.Stacks433.Two.Ground.TopNumbers
end
