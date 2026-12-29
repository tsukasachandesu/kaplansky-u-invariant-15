import H4LinesNewton
import H4HRRCharacter

/-! # 点への HRR の被積分式と H4 の補正類

Stacks の Newton 和から、階数を引いた Chern 指標を作る。
整数の t と t₂ を作ってから有理係数へ移す。法 8 の環では割らない。
-/
noncomputable section
namespace H4.HRR.Newton
open AlgebraicGeometry H4.LM PowerSeries H4.HRR.GradedComplete
set_option maxHeartbeats 700000
variable {R : Type*} [CommRing R] [Algebra ℚ R] (c : ℕ → R)

def character : R⟦X⟧ := PowerSeries.mk fun n => (n.factorial : ℚ)⁻¹ • sums c n

theorem character_zero : coeff 0 (character c) = 0 := by
  rw [character,coeff_mk,sums,newtonPowerSum_zero,smul_zero]

theorem character_three : coeff 3 (character c) = (1/6 : ℚ) • Todd.s3 c := by
  rw [character,coeff_mk,sum₃]
  norm_num [Nat.factorial]

theorem character_six : coeff 6 (character c) = (1/720 : ℚ) • Todd.s6 c := by
  rw [character,coeff_mk,sum₆]
  norm_num [Nat.factorial]

/-- A = [T] − rk(T)。有理 Chow 環での式には整数の誤差項もない。 -/
theorem rr_three :
    2 * coeff 3 (virtual₃ (character c) * td (character c)) = Todd.t c := by
  rw [eval₃ (character_zero c),character_three,Todd.t]
  algebra

theorem rr_six :
    4 * coeff 6 (ch₆ (character c) * td (character c)) = Todd.t2 c := by
  have h : Todd.t2 c = (1/2 : ℚ) • (Todd.s3 c ^ 2 - 7 * Todd.s6 c) := by
    rw [← Todd.twice_t2]
    algebra
  rw [eval₆ (character_zero c),character_three,character_six,h]
  algebra

/-- 整数係数側から写した t と t₂ を、同一の Chern 指標で表す。 -/
theorem integral_image {S : Type*} [Ring S] (f : S →+* R) (b : ℕ → S) :
    let a := character (fun i => f (b i))
    f (Todd.t b) = 2 * coeff 3 (virtual₃ a * td a) ∧
    f (Todd.t2 b) = 4 * coeff 6 (ch₆ a * td a) := by
  dsimp only
  rw [Todd.map_t,Todd.map_t2,rr_three,rr_six]
  exact ⟨rfl,rfl⟩

#check rr_three
#check rr_six
#check integral_image
#print axioms rr_three
#print axioms rr_six
#print axioms integral_image
end H4.HRR.Newton
end
