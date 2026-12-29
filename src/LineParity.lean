import LineQuadric
import LineNorm
import LineEven
import CleanPencil
import PlaneSpecialize

/-!
# A line obstruction in the matrix case

The primitive polynomial vector on the line has even degree, so the
norm of V has total degree congruent to two modulo four.
-/

namespace Kap15.Line
open Subform Polynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a : Fin 15 → F} {b : Fin 16 → F} {x d : Fin 15 → L}
variable {U V : Fin 15 → Poly14 F}

def OddNoPlane {E : Type} [Field E] (a : Fin 15 → E) : Prop :=
  ∀ (M : Type) [Field M] [Algebra E M] [FiniteDimensional E M],
    Odd (Module.finrank E M) → NoPlane (fun i => algebraMap E M (a i))

theorem sol_isotropic {A U V : Fin 15 → L[X]} {w : L[X]}
    (he : Q A U = -(w^2) * Q A V) (ho : B A U V = 0) :
    Q A (fun i => U i + w * V i) = 0 := by
  simpa [he,ho,sub_eq_add_neg] using Qline A U V 1 (-w)

theorem norm_degree [Infinite L] [NeZero (2 : L)] (ha : Aniso a) (hb : Aniso b)
    (g : OnLine b x d) (hn : OddNoPlane (fun i => algebraMap F L (a i)))
    (h : BinaryRep (fun i => MvPolynomial.C (a i)) (chartRatio b) U V)
    (hc : Clean (chartRatio b) U V) : (normPoly a V).totalDegree % 4 = 2 := by
  let j := restrict F (front x) (front d)
  let w := lin (x (Fin.last 14)) (d (Fin.last 14))
  let A := fun i => algebraMap F L (a i)
  let u := fun i => j (U i)
  let v := fun i => j (V i)
  have hd := independent (g.infinity (diag_ne hb))
  have hw : w.natDegree = 1 := natDegree_linear (last_ne g hb)
  have hp : j (chartRatio b) = -(w^2) := by
    rw [show w^2 = -j (chartRatio b) from square_restrict g,neg_neg]
  have hr := h.map j (restrict_inj _ _ hd)
  have hrep : BinaryRep (fun i => C (A i)) (-(w^2)) u v := by
    rw [hp] at hr
    simpa only [j,restrict_C] using! hr
  have hq : Q (fun i => C (A i)) (sol x d U V) = 0 :=
    sol_isotropic (w := w) hrep.norm hrep.orth
  have ha' (i) : A i ≠ 0 := (_root_.map_ne_zero _).mpr (anisotropic_coeff_ne_zero a ha i)
  have hev : Even (ht (sol x d U V)) := line_even ha' hn _ hq (primitive g hb hc)
  have hu := restrict_bound (x := front x) ha hd U
  have hv := restrict_bound (x := front x) ha hd V
  have hh : ht (sol x d U V) = ht v + 1 :=
    ht_solution hw hu hv hrep.nz hrep.norm hrep.orth
  have he : (normPoly a V).totalDegree = 2 * ht v := by
    rw [←degree_restrict (front x) (front d) hd]
    simp only [normPoly,map_sum,map_mul,map_pow,restrict_C]
    exact ht_norm hv
  rw [hh] at hev
  obtain ⟨k,hk⟩ := hev
  omega

theorem has_plane [Infinite F] [NeZero (2 : F)] [Infinite L] [NeZero (2 : L)]
    (ha : Aniso a) (hb : Aniso b) (g : OnLine b x d)
    (hn : OddNoPlane (fun i => algebraMap F L (a i)))
    (hV : normPoly a V ≠ 0)
    (he : MvPolynomial.C (b (Fin.castSucc (Fin.last 14))) * normPoly a U =
      chartPoly b * normPoly a V) (ho : dotPoly a U V = 0) : HasTwoPlane a := by
  obtain ⟨u,v,h,hc⟩ := clean_pencil hb hV he ho
  have hdeg := norm_degree ha hb g hn h hc
  obtain ⟨p,hp,_,plane,hm⟩ := clean_plane_factor ha h hc (by omega)
  exact plane_specialize ha hp plane hm

end Kap15.Line
