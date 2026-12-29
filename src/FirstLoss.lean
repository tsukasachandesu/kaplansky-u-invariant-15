import IndexTower
import PolynomialStep

/-!
# Polynomial equations forced by the first loss of anisotropy

The two polynomial vectors are the real and radical parts of a point on the
original quadric over the function field of the sixteen-form. This reduction
keeps the entire finite history and, at the last field, the precise matrix
size of the even Clifford algebra.
-/

namespace Kap15
open KaplanskyUInvariant MvPolynomial

noncomputable def chartPoly {F : Type} [Field F] (b : Fin 16 → F) : Poly14 F :=
  C (b (Fin.last 15)) + ∑ k : Fin 14, C (b k.castSucc.castSucc) * X k ^ 2

noncomputable def normPoly {F : Type} [Field F] (a : Fin 15 → F)
    (U : Fin 15 → Poly14 F) : Poly14 F := ∑ j, C (a j) * U j ^ 2

noncomputable def dotPoly {F : Type} [Field F] (a : Fin 15 → F)
    (U V : Fin 15 → Poly14 F) : Poly14 F := ∑ j, C (a j) * U j * V j

theorem chart_ne {F : Type} [Field F] {b : Fin 16 → F} (hb : Aniso b) :
    chartPoly b ≠ 0 := by
  intro he
  have h := congrArg (MvPolynomial.eval (fun _ : Fin 14 => (0 : F))) he
  exact anisotropic_coeff_ne_zero b hb (Fin.last 15) (by simpa [chartPoly] using h)

theorem normPoly_ne {F : Type} [Field F] {a : Fin 15 → F} (ha : Aniso a)
    {V : Fin 15 → Poly14 F} (hv : V ≠ 0) : normPoly a V ≠ 0 :=
  fun h => hv (aniso_polynomial ha V h)

/-- An explicit polynomial obstruction. Both norms are nonzero. -/
def Pencil {F : Type} [Field F] (a : Fin 15 → F) (b : Fin 16 → F) : Prop :=
  ∃ U V : Fin 15 → Poly14 F, normPoly a U ≠ 0 ∧ normPoly a V ≠ 0 ∧
    C (b (Fin.castSucc (Fin.last 14))) * normPoly a U = chartPoly b * normPoly a V ∧
    dotPoly a U V = 0

theorem aniso_of_no_pencil {F : Type} [Field F] [NeZero (2 : F)]
    {a : Fin 15 → F} {b : Fin 16 → F} (ha : Aniso a) (hb : Aniso b) (hp : ¬ Pencil a b) :
    Aniso (fun i => algebraMap F (Quad b) (a i)) := by
  apply quadric_anisotropic_of_poly_obstruction (d := 7) a b hb
  intro R p U V eq ortho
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

/-- A witness to the failure of the construction, with no infinite tower and
no unknown invariant of an arbitrary field in the statement. -/
def FirstLoss : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : K₀ →+* F)
    (b : Fin 16 → F), Reached F f ∧ LargeIndex (coeff f) ∧ Aniso (coeff f) ∧ Aniso b ∧
    MatrixCase (fun j => algebraMap F (Quad b) (coeff f j)) ∧ Pencil (coeff f) b

theorem of_no_first_loss (h : ¬ FirstLoss) : IsUInvariant 15 := by
  apply of_reached
  intro F _ f history
  induction history with
  | base => exact generic_anisotropic 15
  | @extend F inst f prior b hb hn ih =>
    have := charZero_stage f
    by_contra bad
    have hm := matrix_of_isotropic (Reached.extend prior b hb) bad
    have hp : Pencil (coeff f) b := by
      by_contra missing
      exact bad (aniso_of_no_pencil ih hb missing)
    exact h ⟨F, inst, inferInstance, f, b, prior, index_tower prior, ih, hb, hm, hp⟩

theorem first_loss_of_no_field (h : ¬ IsUInvariant 15) : FirstLoss :=
  Classical.byContradiction fun e => h (of_no_first_loss e)

end Kap15
