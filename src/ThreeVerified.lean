import Split15
import DivisionStep
import Converse

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
open Kap15 MvPolynomial

set_option maxHeartbeats 1500000 in
theorem division_verified : H3 := by
  unfold H3
  intro Mat F _ _ a ha hd b hb R L δ Q _ p U V eq ortho
  have keep : Aniso (fun i => algebraMap F (Quad b) (a i)) :=
    Kap15.Hilbert.division_step (anisotropic_coeff_ne_zero a ha)
      (anisotropic_coeff_ne_zero b hb) hd
  have hp : ¬ Pencil a b := fun h => h.not_aniso hb keep
  have eq' : C (b (Fin.castSucc (Fin.last 14))) * normPoly a U =
      chartPoly b * normPoly a V := eq
  have hV : normPoly a V = 0 := by
    by_contra hn
    have hU : normPoly a U ≠ 0 := by
      intro h
      rw [h, mul_zero] at eq'
      exact mul_ne_zero (chart_ne hb) hn eq'.symm
    exact hp ⟨U, V, hU, hn, eq', ortho⟩
  have hU : normPoly a U = 0 := by
    rw [hV, mul_zero] at eq'
    exact (mul_eq_zero.mp eq').resolve_left
      (C_ne_zero.mpr (anisotropic_coeff_ne_zero b hb _))
  exact ⟨aniso_polynomial ha U hU, aniso_polynomial ha V hV⟩

theorem of_last (h4 : H4) :
    type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen :=
  of_two_obstructions division_verified h4

#print axioms division_verified
#print axioms of_last
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
