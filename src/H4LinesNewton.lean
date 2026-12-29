import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.NewtonPowerSum
import H4Todd
import Mathlib.Tactic.NormNum

/-! # Stacks の Newton 和を H4 の二つの補正多項式と同定する -/
noncomputable section
namespace H4.HRR.Newton
open AlgebraicGeometry H4.LM
variable {R : Type*} [CommRing R] (c : ℕ → R)
set_option maxHeartbeats 1200000

/-- 正の次数では接束から階数を引いても変わらない。 -/
def sums := newtonPowerSum (0 : R) (fun i => c i.val)

theorem sum₃ : sums c 3 = Todd.s3 c := by
  norm_num [sums,newtonPowerSum_succ,Finset.sum_range_succ,Nat.succPNat,Todd.s3]
  ring

theorem sum₆ : sums c 6 = Todd.s6 c := by
  norm_num [sums,newtonPowerSum_succ,Finset.sum_range_succ,Nat.succPNat,Todd.s6,Todd.s3]
  ring

theorem integral_pair : -sums c 3 = Todd.t c ∧
    sums c 3 ^ 2 - 7 * sums c 6 = 2 * Todd.t2 c := by
  rw [sum₃,sum₆,Todd.twice_t2,Todd.t]
  exact ⟨rfl,rfl⟩

#check integral_pair
#print axioms integral_pair
end H4.HRR.Newton
end
