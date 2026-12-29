import LineObstruction

/-!
# Restricting the sixteen-variable affine chart to a general line
-/

namespace Kap15.Line
open Subform Polynomial
variable {F E : Type} [Field F] [Field E] [Algebra F E]
    {b : Fin 16 → F} {x y : Fin 15 → E}

noncomputable def along (x y : Fin 15 → E) : Fin 15 → RatFunc E :=
  fun i => algebraMap E[X] (RatFunc E) (lin (x i) (y i))

theorem along_eq (x y : Fin 15 → E) (i : Fin 15) :
    along x y i = algebraMap E (RatFunc E) (x i) + RatFunc.X * algebraMap E (RatFunc E) (y i) := by
  simp only [along,lin,map_add,map_mul,RatFunc.algebraMap_X]
  rw [add_comm,mul_comm]
  rfl

theorem along_eval (x y : Fin 15 → E) (p : Poly14 F) :
    MvPolynomial.aeval (front (along x y)) p =
    algebraMap E[X] (RatFunc E) (restrict F (front x) (front y) p) := by
  let j := algebraMap E[X] (RatFunc E)
  let f := IsScalarTower.toAlgHom F E (RatFunc E)
  have hj (c : E) : j (C c) = f c := rfl
  have he : along x y = pt (f ∘ x) (f ∘ y) (j X) := funext (map_lin f j hj x y)
  rw [he]
  exact (map_restrict f j hj x y p).symm

theorem along_indep [NeZero (2 : E)] (hb : Aniso b) (h : OnLine b x y) :
    AlgebraicIndependent F (front (along x y)) := by
  intro p q hq
  rw [along_eval,along_eval] at hq
  apply restrict_inj (front x) (front y) (independent (h.infinity (diag_ne hb)))
  exact IsFractionRing.injective E[X] (RatFunc E) hq

theorem along_quad [NeZero (2 : E)] (hb : Aniso b) (h : OnLine b x y) :
    Q (fun i => algebraMap F (RatFunc E) (b i))
      (Fin.snoc (α := fun _ => RatFunc E) (along x y) 1) = 0 := by
  let j := algebraMap E[X] (RatFunc E)
  let f := IsScalarTower.toAlgHom F E (RatFunc E)
  have hj (c : E) : j (C c) = f c := rfl
  have he : along x y = pt (f ∘ x) (f ∘ y) (j X) := funext (map_lin f j hj x y)
  have : NeZero (2 : RatFunc E) := NeZero.nat_of_injective (n := 2) (algebraMap E (RatFunc E)).injective
  have hq := (h.map f).on_quadric (j X)
  rw [←he] at hq
  simp only [Q,diag_eq hb,chartConst,map_mul,map_neg,mul_assoc,←Finset.mul_sum] at hq
  rw [Q,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,one_pow,mul_one]
  apply mul_left_cancel₀ (show algebraMap F (RatFunc E) (chartWeight b) ≠ 0 from
    (_root_.map_ne_zero _).mpr (inv_ne_zero (anisotropic_coeff_ne_zero b hb _)))
  rw [mul_zero,mul_add,hq,neg_add_cancel]

variable [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)]

def Tracks (x y : Fin 15 → E) (φ : Quad b →ₐ[F] RatFunc E) : Prop :=
  ∀ i : Fin 15, φ (Hilbert.standard (m := 13) b i.castSucc) = along x y i

theorem line_map [NeZero (2 : E)] (hb : Aniso b) (h : OnLine b x y) :
    ∃ φ : Quad b →ₐ[F] RatFunc E, Tracks x y φ := by
  have : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) :=
    inferInstanceAs (Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t))
  let z := Fin.snoc (α := fun _ => RatFunc E) (along x y) 1
  have hl : z (Fin.last 15) = 1 := Fin.snoc_last ..
  have hi : Function.Injective (MvPolynomial.aeval (R := F)
      (fun i : Fin 14 => z i.castSucc.castSucc)) := by
    simp only [z,Fin.snoc_castSucc]
    exact along_indep hb h
  obtain ⟨φ,hf,hw⟩ := Hilbert.chart_of_coords (m := 13) hb z hl (along_quad hb h) hi
  refine ⟨φ,fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    rw [Hilbert.standard_root]
    simpa only [z,Fin.snoc_castSucc] using! hw
  | cast i =>
    rw [Hilbert.standard_front]
    simpa only [z,Fin.snoc_castSucc] using! hf i

end Kap15.Line
#print axioms Kap15.Line.line_map
