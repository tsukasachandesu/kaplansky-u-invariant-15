import FormalConjectures.Paper.KaplanskyUInvariant
import H4Closed

/-!
# A field of u-invariant 15

The upstream declaration fixes the type only. The proof combines the field tower with
the unconditional result on preservation of anisotropy.
-/

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2

/-- There exists a field of characteristic different from two with u-invariant 15. -/
theorem OMA.solution : type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen := by
  exact of_last H4.Stacks433.TowerDelta.h4_closed
