import PlaneStep

/-!
# The remaining matrix-to-matrix transition

Here the degree of a field supporting a totally isotropic two-plane
first becomes two modulo four. The even Clifford index is 64 both
before and after the transition.
-/
namespace Kap15

def MatrixPlane : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : K₀ →+* F) (b : Fin 16 → F)
    (_ : Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r)),
    let a' := fun i => algebraMap F (Quad b) (coeff f i)
    Reached F f ∧ MatrixCase (coeff f) ∧ Aniso (coeff f) ∧ ¬HasTwoPlane (coeff f) ∧
      Aniso b ∧ Aniso a' ∧ MatrixCase a' ∧ HasTwoPlane a' ∧ OddPfister a'


theorem FirstPlane.matrix (h : FirstPlane) : MatrixPlane := by
  obtain ⟨F,_,_,f,b,hb,hr,hi,ha,hp,han,ha',hm',hp',ho⟩ := h
  have hm : MatrixCase (coeff f) := hi.resolve_left fun hd =>
    Hilbert.no_plane_step (coeff_ne f) (anisotropic_coeff_ne_zero b han) hd hp'
  exact ⟨F,inferInstance,inferInstance,f,b,hb,hr,hm,ha,hp,han,ha',hm',hp',ho⟩

theorem FirstLoss.matrix_plane (h : FirstLoss) : MatrixPlane := h.first_plane.matrix

end Kap15

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
open Kap15

theorem h4_of_no_matrix_plane (h : ¬ MatrixPlane) : H4 :=
  h4_of_no_first_plane fun p => h p.matrix

theorem fifteen_of_no_matrix_plane (h : ¬ MatrixPlane) :
    type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen :=
  of_last (h4_of_no_matrix_plane h)

#print axioms Kap15.FirstLoss.matrix_plane
#print axioms fifteen_of_no_matrix_plane
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
