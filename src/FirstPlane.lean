import LineObstruction
import ThreeVerified

/-!
# The first appearance of a plane of degree two modulo four

The remaining condition is only a sufficient one for the matrix step.
It is not assumed in the deduction of the first appearance from failure
of the desired construction.
-/

namespace Kap15
open MvPolynomial

theorem no_plane_at_division {F : Type} [Field F] [NeZero (2 : F)] {a : Fin 15 → F}
    (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (EvenAlg a)) : ¬ HasTwoPlane a := by
  rintro ⟨E,_,_,_,he,x,y,li,hx,hy,hxy⟩
  have h := (plane_degree ha (Or.inl hd) li hx hy hxy).2 hd
  omega

def FirstPlane : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : K₀ →+* F) (b : Fin 16 → F)
    (_ : Fact (∀ r : Rat14 F, r ^ 2 ≠ rad b + 0*r)),
    let a' := fun i => algebraMap F (Quad b) (coeff f i)
    Reached F f ∧ LargeIndex (coeff f) ∧ Aniso (coeff f) ∧ ¬HasTwoPlane (coeff f) ∧
      Aniso b ∧ Aniso a' ∧ MatrixCase a' ∧ HasTwoPlane a' ∧ OddPfister a'

theorem Reached.before_first_plane {F : Type} [Field F] {f : K₀ →+* F}
    (hr : Reached F f) (h : ¬ FirstPlane) : Aniso (coeff f) ∧ ¬HasTwoPlane (coeff f) := by
  induction hr with
  | base =>
    have hd : NoZeroDivisors (EvenAlg (coeff (RingHom.id K₀))) := Seed.generic_even_division 15
    exact ⟨aniso_at_division _ hd,no_plane_at_division (coeff_ne _) hd⟩
  | @extend F inst f prior b hb hn ih =>
    have h₀ := charZero_stage f
    have hi := index_tower prior
    have ha := aniso_of_no_two_plane ih.1 hb hi ih.2
    refine ⟨ha,?_⟩
    let g := (algebraMap F (Quad b)).comp f
    intro hp
    have hm : MatrixCase (coeff g) :=
      (index_tower (Reached.extend prior b hb)).resolve_left
        (fun hd => no_plane_at_division (coeff_ne g) hd hp)
    have := charZero_stage g
    exact h ⟨F,inst,h₀,f,b,hn,prior,hi,ih.1,ih.2,hb,ha,hm,hp,hp.odd_pfister ha⟩

theorem FirstLoss.first_plane (h : FirstLoss) : FirstPlane := by
  by_contra hn
  obtain ⟨F,_,_,f,_,hr,_,_,_,_,_,hp⟩ := h.two_plane
  exact (hr.before_first_plane hn).2 hp

theorem trivial_of_no_plane {F : Type} [Field F] [CharZero F] {a : Fin 15 → F}
    {b : Fin 16 → F} (ha : Aniso a) (hb : Aniso b) (hi : LargeIndex a) (hn : ¬HasTwoPlane a)
    {U V : Fin 15 → Poly14 F}
    (he : C (b (Fin.castSucc (Fin.last 14))) * normPoly a U = chartPoly b * normPoly a V)
    (ho : dotPoly a U V = 0) : U = 0 ∧ V = 0 := by
  have hV : normPoly a V = 0 := by
    by_contra hv
    have hu : normPoly a U ≠ 0 := by
      intro h
      rw [h,mul_zero] at he
      exact mul_ne_zero (chart_ne hb) hv he.symm
    have hp : Pencil a b := ⟨U,V,hu,hv,he,ho⟩
    exact hn (hp.has_two_plane ha hb hi)
  rw [hV,mul_zero] at he
  have hU := (mul_eq_zero.mp he).resolve_left
    (C_ne_zero.mpr (anisotropic_coeff_ne_zero b hb _))
  exact ⟨aniso_polynomial ha U hU,aniso_polynomial ha V hV⟩

end Kap15

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
open Kap15

set_option maxHeartbeats 1250000 in
theorem h4_of_no_first_plane (h : ¬ FirstPlane) : H4 := by
  unfold H4
  intro R₀ K₀ a₀ Mat Reach F _ _ p a history ha hm b hb R P U V he ho
  have hr : Reached F p := history (fun E _ f => Reached E f) Reached.base
    (fun E iE g prior c hc hn => @Reached.extend E iE g prior c hc hn)
  exact trivial_of_no_plane (a := a) (b := b) (U := U) (V := V)
    ha hb (Or.inr hm) (hr.before_first_plane h).2 he ho

theorem fifteen_of_no_first_plane (h : ¬ FirstPlane) :
    type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen :=
  of_last (h4_of_no_first_plane h)

#print axioms Kap15.FirstLoss.first_plane
#print axioms h4_of_no_first_plane
#print axioms fifteen_of_no_first_plane
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
