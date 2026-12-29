import QuaternionFrames
import Determinant

/-!
# An anisotropic six-form of trivial signed discriminant contains a
# biquaternion division algebra in its even Clifford algebra
-/

namespace Kap15.Six
open CliffordAlgebra QuadraticMap

variable {F : Type} [Field F]

def normFive (d : Fin 6 → F) (i : Fin 5) : F := -(d 0)⁻¹ * d i.succ

theorem normFive_ne {d : Fin 6 → F} (hd : ∀ i, d i ≠ 0) (i : Fin 5) :
    normFive d i ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hd _))) (hd _)

theorem normFive_square {d : Fin 6 → F} (hd : ∀ i, d i ≠ 0) (hs : IsSquare (-(∏ i, d i))) :
    IsSquare (∏ i, normFive d i) := by
  have he : (∏ i, normFive d i) = (-(∏ i, d i)) * ((d 0)⁻¹ ^ 3)^2 := by
    rw [Fin.prod_univ_succ d]
    simp only [normFive, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have h := hd 0
    field_simp
    <;> ring
  rw [he]
  exact hs.mul (IsSquare.sq _)

def FiveAniso (w : Fin 5 → F) : Prop :=
  ∀ x : Fin 5 → F, ∀ t : F, Diag w x - t*t = 0 → x = 0 ∧ t = 0

theorem five_aniso [Invertible (2 : F)] {d : Fin 6 → F} (hd : ∀ i, d i ≠ 0)
    (ha : Aniso d) : FiveAniso (normFive d) := by
  let e := diagonalIsometry (m := 5) d (hd 0)
  intro x t ht
  have h := e.map_app (x,t)
  rw [EquivEven.Q'_apply] at h
  change -(d 0)⁻¹ * Diag d (e (x,t)) = Diag (normFive d) x - t*t at h
  have hz := (mul_eq_zero.mp (h.trans ht)).resolve_left (neg_ne_zero.mpr (inv_ne_zero (hd 0)))
  have he := ha (e (x,t)) (by simpa only [Diag, weightedSumSquares_apply, smul_eq_mul,
    _root_.sq] using hz)
  have h0 : (x,t) = (0,0) := e.toLinearEquiv.injective
    (he.trans (map_zero e.toLinearEquiv).symm)
  exact Prod.mk.inj h0

theorem albert_calc {a b c d e s : F} (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0)
    (hp : a*b*c*d*e = s*s) (v : Fin 6 → F) :
    a*b*(a*((v 1/a)*(v 1/a)) + (b*((v 0/b)*(v 0/b)) +
      (c*(v 3*v 3) + (d*(v 4*v 4) + e*((a*b*c*d/s*v 5)*(a*b*c*d/s*v 5))))) - v 2*v 2) =
      a*v 0^2 + b*v 1^2 - a*b*v 2^2 -
        (-(a*b)*c)*v 3^2 - (-(a*b)*d)*v 4^2 +
        (-(a*b)*c)*(-(a*b)*d)*v 5^2 := by
  have he : e*((a*b*c*d/s*v 5)*(a*b*c*d/s*v 5)) = a*b*c*d*v 5^2 := by
    calc
      _ = (a*b*c*d*e)*(a*b*c*d)*v 5^2/(s*s) := by field_simp <;> ring
      _ = _ := by rw [hp]; field_simp
  rw [he]
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
theorem division_five [NeZero (2 : F)] {w : Fin 5 → F} (hw : ∀ i, w i ≠ 0)
    (hs : IsSquare (∏ i, w i)) (ha : FiveAniso w) :
    NoZeroDivisors (Product (w 0) (w 1) (w 2) (w 3)) := by
  obtain ⟨s, hprod⟩ := hs
  have hn : s ≠ 0 := fun h => (Finset.prod_ne_zero_iff.mpr (fun i _ => hw i))
    (hprod.trans (by simp [h]))
  have he : w 0*w 1*w 2*w 3*w 4 = s*s := by
    rw [← hprod]
    simp [Fin.prod_univ_succ]
    <;> ring
  apply KaplanskyAlbert.division_of_anisotropic
  intro v hv
  let x : Fin 5 → F := ![v 1/w 0, v 0/w 1, v 3, v 4, w 0*w 1*w 2*w 3/s*v 5]
  have hx : Diag w x - v 2*v 2 = 0 := by
    have hx' := (albert_calc (hw 0) (hw 1) hn he v).trans hv
    apply (mul_eq_zero.mp (show w 0*w 1*(Diag w x - v 2*v 2) = 0 from ?_)).resolve_left
      (mul_ne_zero (hw 0) (hw 1))
    simpa [x, Diag, weightedSumSquares_apply, Fin.sum_univ_succ] using hx'
  obtain ⟨hx0, h2⟩ := ha x (v 2) hx
  have hk : w 0*w 1*w 2*w 3/s ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw _) (hw _)) (hw _)) (hw _)) hn
  have h0 : v 0 = 0 := (div_eq_zero_iff.mp (show v 0 / w 1 = 0 from congrFun hx0 1)).resolve_right (hw 1)
  have h1 : v 1 = 0 := (div_eq_zero_iff.mp (show v 1 / w 0 = 0 from congrFun hx0 0)).resolve_right (hw 0)
  have h3 : v 3 = 0 := congrFun hx0 2
  have h4 : v 4 = 0 := congrFun hx0 3
  have h5 : v 5 = 0 := (mul_eq_zero.mp (show w 0*w 1*w 2*w 3/s*v 5 = 0 from congrFun hx0 4)).resolve_left hk
  funext i
  fin_cases i <;> assumption

abbrev Bi (d : Fin 6 → F) := Product (normFive d 0) (normFive d 1) (normFive d 2) (normFive d 3)

theorem division_six [Invertible (2 : F)] [NeZero (2 : F)] {d : Fin 6 → F}
    (hd : ∀ i, d i ≠ 0) (hs : IsSquare (-(∏ i, d i))) (ha : Aniso d) :
    NoZeroDivisors (Bi d) :=
  division_five (normFive_ne hd) (normFive_square hd hs) (five_aniso hd ha)

noncomputable def biEven [Invertible (2 : F)] {d : Fin 6 → F} (hd : ∀ i, d i ≠ 0) :
    Bi d →ₐ[F] even (Diag d) :=
  let e := diagonalIsometry (m := 5) d (hd 0)
  let g := removeLine (neg_ne_zero.mpr (inv_ne_zero (hd 0))) e
  g.symm.toAlgHom.comp (product_map (normFive d))

end Kap15.Six
