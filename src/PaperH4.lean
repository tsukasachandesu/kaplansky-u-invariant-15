import CriticalLoss
import ModEight

/-! Checks local to the 15-dimensional argument. The geometric existence
of cycle data is a separate obligation. No Chow operations are postulated. -/

namespace Kap15.ModEight

/-- For the reduced pair (9,10), k=1,…,4 in the integrated paper.
H^(9-k) = 2 ℓ_(k-1). The first component contributes choose i r
when i+r=k-1. The operation on the second component is Sq^(i+1),
so i>2 drops out by instability. -/
def sqWeight (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 4, if i ≤ j then 2 * i.choose (j - i) else 0

/-- The middle square also contributes 2 at i=2. Only the coefficient
of Sq^1 survives modulo 4. -/
theorem sqWeights :
    sqWeight 0 = 2 ∧ sqWeight 1 = 4 ∧ sqWeight 2 + 2 = 8 := by
  decide

/-- Each coefficient uses integral lifts. The term 4 * cross absorbs
the unequal pairs in the square and all choices of lifts. -/
theorem square_coefficient (B₀ s₁ s₂ s₃ cross : ℤ)
    (h : 2 * B₀ = (sqWeight 0 : ℤ) * s₁ + (sqWeight 1 : ℤ) * s₂ +
      (sqWeight 2 : ℤ) * s₃ + 2 * s₃ + 4 * cross) :
    B₀ % 2 = s₁ % 2 := by
  have w₂ : sqWeight 2 = 6 := by decide
  rw [sqWeights.1, sqWeights.2.1, w₂] at h
  norm_num at h
  omega

end Kap15.ModEight

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
open Kap15

/-- Direct connection from the paper's four geometric inputs to the
actual polynomial obstruction H4. -/
theorem h4_of_cycle_data (G : ModEight.CycleData) : H4 :=
  h4_of_aniso fun _ _ _ h => ModEight.remains_anisotropic G h

#print axioms Kap15.ModEight.sqWeights
#print axioms Kap15.ModEight.square_coefficient
#print axioms h4_of_cycle_data
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
