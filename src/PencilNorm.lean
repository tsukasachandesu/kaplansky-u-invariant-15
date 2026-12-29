import SubformBound
import FirstLoss

/-!
# An obstruction for every first-loss pencil

In dimension 15 the orthogonal pair extracted from a putative first loss
spans a plane over the rational function field of the 14 variables. Even
after changing the basis of that plane, it cannot represent any nonzero
constant of the preceding field. Equivalently its multiplier does not lie
in the product of the base constants and the quadratic norm subgroup.
-/

namespace Kap15.Subform
open MvPolynomial
variable {n m : ℕ}

section Rotation
variable {L : Type*} [Field L]

theorem turn {a u v : Fin n → L} {p : L} (h : Q a u = p * Q a v) (ho : B a u v = 0)
    (x y : L) :
    let v' := fun i => x * u i - y * v i
    let u' := fun i => y * u i - -(p * x) * v i
    Q a v' = Q a v * (y^2 + p * x^2) ∧ Q a u' = p * Q a v' ∧ B a v' u' = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Qline, h, ho]; ring
  · rw [Qline, Qline, h, ho]; ring
  · rw [Bline, Bsym, Bline, Bself, ho, Bsym, Bline, Bself, Bsym a v u, ho, h]
    ring

end Rotation

section Constants
variable {F : Type} [Field F] [Infinite F] [NeZero (2 : F)]

/-- A constant line orthogonal to a representation of a generic
diagonal polynomial costs one extra dimension. -/
theorem pair_bound {a : Fin n → F} (ha : ∀ x, Q a x = 0 → x = 0)
    {b : Fin m → F} {c l : F} (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0) (hl : l ≠ 0)
    (y z : Fin n → Rat F m)
    (hy : Q (fun i => algebraMap F (Rat F m) (a i)) y = algebraMap F (Rat F m) l)
    (hz : Q (fun i => algebraMap F (Rat F m) (a i)) z =
      algebraMap (Poly F m) (Rat F m) (gen b c))
    (ho : B (fun i => algebraMap F (Rat F m) (a i)) y z = 0) : m+2 ≤ n := by
  let w : Fin 0 → Fin n → F := Fin.elim0
  let A := fun i => algebraMap F (Rat F m) (a i)
  have hw : Frame a w := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hrep : Rep a w (C l : Poly F m) := of_rat y hy (fun i => Fin.elim0 i)
  obtain ⟨v,hv,hvo⟩ := specialize hrep
  let V := fun i => algebraMap F (Rat F m) (v i)
  have hA : ∀ x, Q A x = 0 → x = 0 := anisotropic_fractionRing_mvPolynomial m a ha
  have he : Q A y = Q A V := by rw [show Q A y = _ from hy, ← hv, Qmap]
  let W : Fin 0 → Fin n → Rat F m := Fin.elim0
  obtain ⟨z',hz',hvz',_⟩ := move_ortho hA W y z V he ho
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have hrep' : Rep a (Fin.cons v w) (gen b c) := by
    refine of_rat z' (hz'.trans hz) ?_
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hvz'
    | succ j => exact Fin.elim0 j
  have h := rep_bound ha (hw.insert v (by rw [hv]; exact hl) hvo) hb hc hrep'
  omega

omit [Infinite F] [NeZero (2 : F)] in
theorem gen_scale (b : Fin m → F) (c k : F) :
    gen (fun i => k * b i) (k * c) = C k * gen b c := by
  unfold gen
  simp only [map_mul, mul_add, Finset.mul_sum, mul_assoc]

/-- The plane is orthogonal with ratio p. A nonzero constant in its
value set would give a representation of a form of dimension m+2. -/
theorem plane_bound {a : Fin n → F} (ha : ∀ x, Q a x = 0 → x = 0)
    {b : Fin m → F} {c k : F} (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0) (hk : k ≠ 0)
    {p : Rat F m} (hp : p = algebraMap F (Rat F m) k *
      algebraMap (Poly F m) (Rat F m) (gen b c))
    (u v : Fin n → Rat F m)
    (hu : Q (fun i => algebraMap F (Rat F m) (a i)) u =
        p * Q (fun i => algebraMap F (Rat F m) (a i)) v)
    (ho : B (fun i => algebraMap F (Rat F m) (a i)) u v = 0)
    (x y : Rat F m) (l : F) (hl : l ≠ 0)
    (hs : Q (fun i => algebraMap F (Rat F m) (a i)) v *
      (y^2 + p * x^2) = algebraMap F (Rat F m) l) : m+2 ≤ n := by
  obtain ⟨ht,hu',ho'⟩ := turn hu ho x y
  have ht' := ht.trans hs
  have hkl := mul_ne_zero hk hl
  apply pair_bound ha (b := fun i => k*l*b i) (c := k*l*c)
    (fun i => mul_ne_zero hkl (hb i)) (mul_ne_zero hkl hc) hl _ _ ht' _ ho'
  rw [hu', ht', hp, gen_scale, map_mul]
  have hj : ∀ x : F, algebraMap (Poly F m) (Rat F m) (C x) = algebraMap F (Rat F m) x :=
    fun _ => rfl
  rw [hj, map_mul]
  ring

end Constants

end Kap15.Subform

namespace Kap15
open Subform MvPolynomial
variable {F : Type} [Field F]

/-- The multiplier avoids the constants times norms of the quadratic chart
extension. The norm of y + sqrt(rad b) x is y² − rad b x². -/
def AvoidsNorm (b : Fin 16 → F) (d : Rat14 F) : Prop :=
  ∀ (x y : Rat14 F) (l : F), l ≠ 0 →
    d * (y^2 - rad b * x^2) ≠ algebraMap F (Rat14 F) l

theorem chart_identity (b : Fin 16 → F) :
    -rad b = algebraMap F (Rat14 F) (b (Fin.castSucc (Fin.last 14)))⁻¹ *
      algebraMap (Poly14 F) (Rat14 F) (chartPoly b) := by
  have hc (x : F) : algebraMap (Poly14 F) (Rat14 F) (C x) = algebraMap F (Rat14 F) x := rfl
  simp only [rad, chartPoly, neg_mul, neg_neg, map_inv₀, map_add, map_sum, map_pow, map_mul, hc]

/-- Every orthogonal pencil, over an arbitrary infinite field of
characteristic different from two, has this norm obstruction. -/
theorem pencil_avoids_norm [Infinite F] [NeZero (2 : F)] {a : Fin 15 → F} {b : Fin 16 → F}
    (ha : Aniso a) (hb : Aniso b) (U V : Fin 15 → Poly14 F)
    (he : C (b (Fin.castSucc (Fin.last 14))) * normPoly a U =
      chartPoly b * normPoly a V)
    (ho : dotPoly a U V = 0) :
    AvoidsNorm b (algebraMap (Poly14 F) (Rat14 F) (normPoly a V)) := by
  let j := algebraMap (Poly14 F) (Rat14 F)
  let k := b (Fin.castSucc (Fin.last 14))
  let A := fun i => algebraMap F (Rat14 F) (a i)
  let u := fun i => j (U i)
  let v := fun i => j (V i)
  have hk : k ≠ 0 := anisotropic_coeff_ne_zero b hb _
  have hk' : algebraMap F (Rat14 F) k ≠ 0 := (map_ne_zero_iff _ (algebraMap F (Rat14 F)).injective).mpr hk
  have hu : Q A u = j (normPoly a U) := (Qmap j (fun i => C (a i)) U).symm
  have hv : Q A v = j (normPoly a V) := (Qmap j (fun i => C (a i)) V).symm
  have he' : Q A u = -rad b * Q A v := by
    rw [hu, hv, chart_identity, map_inv₀, mul_assoc]
    apply mul_left_cancel₀ hk'
    rw [mul_inv_cancel_left₀ hk']
    exact (map_mul j _ _).symm.trans ((congrArg j he).trans (map_mul j _ _))
  have ho' : B A u v = 0 :=
    (Bmap j (fun i => C (a i)) U V).symm.trans ((congrArg j ho).trans (map_zero j))
  intro x y l hl hz
  have hdim := plane_bound (a := a) (m := 14) ha
    (b := fun i : Fin 14 => b i.castSucc.castSucc) (c := b (Fin.last 15))
    (fun _ => anisotropic_coeff_ne_zero b hb _) (anisotropic_coeff_ne_zero b hb _)
    (inv_ne_zero hk) (chart_identity b) u v he' ho' x y l hl
    (by rw [show Q A v = _ from hv, neg_mul, ← sub_eq_add_neg]; exact hz)
  exact (by decide : ¬ (14 + 2 ≤ 15)) hdim

theorem AvoidsNorm.not_constant_square {b : Fin 16 → F} {d : Rat14 F}
    (h : AvoidsNorm b d) (z : Rat14 F) (hz : z ≠ 0) (c : F) (hc : c ≠ 0) :
    d ≠ algebraMap F (Rat14 F) c * z^2 := by
  intro e
  apply h 0 z⁻¹ c hc
  rw [e]
  simp [hz]

/-- None of the possible second polynomial vectors of a first loss
can have norm in a constant square class. -/
theorem FirstLoss.has_nonconstant_multiplier (h : FirstLoss) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (f : K₀ →+* F)
      (b : Fin 16 → F) (U V : Fin 15 → Poly14 F),
      Reached F f ∧ LargeIndex (coeff f) ∧ Aniso (coeff f) ∧ Aniso b ∧
      MatrixCase (fun i => algebraMap F (Quad b) (coeff f i)) ∧
      normPoly (coeff f) U ≠ 0 ∧ normPoly (coeff f) V ≠ 0 ∧
      C (b (Fin.castSucc (Fin.last 14))) * normPoly (coeff f) U =
        chartPoly b * normPoly (coeff f) V ∧ dotPoly (coeff f) U V = 0 ∧
      AvoidsNorm b (algebraMap (Poly14 F) (Rat14 F) (normPoly (coeff f) V)) := by
  obtain ⟨F,inst,cz,f,b,hf,hind,ha,hb,mat,U,V,hU,hV,he,ho⟩ := h
  exact ⟨F,inst,cz,f,b,U,V,hf,hind,ha,hb,mat,hU,hV,he,ho,
    pencil_avoids_norm ha hb U V he ho⟩

end Kap15
