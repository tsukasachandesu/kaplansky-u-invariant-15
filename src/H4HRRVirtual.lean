import H4HRRToddDegree

/-! # Two integral virtual classes for the point calculation

A is the rank-zero tangent class, E and G are successive exterior squares.
The classes only use sums, differences, products and these two squares.
In particular no division is performed in K₀.
-/

noncomputable section
namespace H4.HRR
open PowerSeries
set_option maxHeartbeats 400000
universe u v

def virtual₃ {K : Type*} [Ring K] (a : K) : K := a * a * a - 3 • a - 30 • (1 : K)

def virtual₆ {K : Type*} [Ring K] (a e g : K) : K :=
    938 • (a) - 303 • (e) - 11 • (g) -
    76 • (a * a) + 16 • (a * e) - 38 • (a * g) +
    11 • (e * e) - 50 • (e * g) - 10 • (g * g) +
    3 • (a * a * a) + 21 • (a * a * e) + 20 • (a * a * g) -
    23 • (a * e * e) + 11 • (a * e * g) + 4 • (a * g * g) -
    4 • (e * e * e) + 10 • (e * e * g) + 2 • (e * g * g)

theorem map_virtual₃ {K L : Type*} [Ring K] [Ring L] (f : K →+* L) (a : K) :
    f (virtual₃ a) = virtual₃ (f a) := by
  simp only [virtual₃, map_sub, map_mul, map_nsmul, map_one]

theorem map_virtual₆ {K L : Type*} [Ring K] [Ring L] (f : K →+* L) (a e g : K) :
    f (virtual₆ a e g) = virtual₆ (f a) (f e) (f g) := by
  simp only [virtual₆, map_sub, map_add, map_mul, map_nsmul]

namespace GradedComplete
open Finset

def doubleWeight (n : ℕ) : ℚ := 2^n

def alt₂ {R : Type*} [Ring R] [Module ℚ R] (a : R⟦X⟧) : R⟦X⟧ :=
  (1/2 : ℚ) • (a*a - scale doubleWeight a)

variable {R : Type u} [CommRing R] [Algebra ℚ R] {a : R⟦X⟧}

theorem alt₂_zero (ha : coeff 0 a = 0) : coeff 0 (alt₂ a) = 0 := by
  rw [alt₂,coeff_smul,map_sub,coeff_scale,convolution,sum_range_one]
  simp [ha]

theorem eval₃ (ha : coeff 0 a = 0) :
    coeff 3 (virtual₃ a * td a) = -(3 • coeff 3 a) := by
  simp only [virtual₃, convolution, sum_range_succ, sum_range_zero, Nat.reduceSub,
    Nat.sub_zero, Nat.reduceAdd, td_3, td_2, td_1, td_zero, ha,
    coeff_one, map_nsmul, map_sub, if_true, if_false, Nat.succ_ne_zero, nsmul_zero, zero_mul,
    mul_zero, zero_add, add_zero, sub_zero]
  algebra

#print axioms eval₃

end GradedComplete

end H4.HRR
end
