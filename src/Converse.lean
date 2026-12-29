import FirstLoss

/-!
# The polynomial obstruction is exact
-/

namespace Kap15
open MvPolynomial

theorem Pencil.not_aniso {F : Type} [Field F] {a : Fin 15 → F} {b : Fin 16 → F}
    (hp : Pencil a b) (hb : Aniso b) :
    ¬ Aniso (fun i => algebraMap F (Quad b) (a i)) := by
  obtain ⟨U, V, hu, _, he, ho⟩ := hp
  let j := algebraMap (Poly14 F) (Rat14 F)
  let d := Fin.castSucc (Fin.last 14)
  let z : Fin 15 → Quad b := fun i => ⟨j (U i), j (V i)⟩
  have hc : ∀ t : F, j (C t) = algebraMap F (Rat14 F) t := fun _ => rfl
  have hr : rad b = -(j (C (b d)))⁻¹ * j (chartPoly b) := by
    simp only [chartPoly, map_add, map_sum, map_mul, map_pow, hc]
    rfl
  have hd : j (C (b d)) ≠ 0 := by
    rw [hc]
    exact (map_ne_zero (algebraMap F (Rat14 F))).mpr (anisotropic_coeff_ne_zero b hb d)
  have hre : j (normPoly a U) + rad b * j (normPoly a V) = 0 := by
    rw [hr, mul_assoc, ← map_mul, ← he, map_mul, neg_mul, ← mul_assoc,
      inv_mul_cancel₀ hd, one_mul, add_neg_cancel]
  have him : 2 * j (dotPoly a U V) = 0 := by simp [ho]
  have hmap : ∀ i, algebraMap F (Quad b) (a i) =
      algebraMap (Rat14 F) (Quad b) (algebraMap F (Rat14 F) (a i)) := fun _ => rfl
  have hz : (∑ i, algebraMap F (Quad b) (a i) * z i ^ 2) = 0 := by
    apply QuadraticAlgebra.ext
    · change QuadraticAlgebra.reₗ (rad b) 0 (∑ i, algebraMap F (Quad b) (a i) * z i ^ 2) = QuadraticAlgebra.reₗ (rad b) 0 0
      rw [map_sum, map_zero]
      simp only [normPoly, map_sum, map_mul, map_pow, hc, Finset.mul_sum,
        ← Finset.sum_add_distrib] at hre
      refine Eq.trans (Finset.sum_congr rfl ?_) hre
      intro i _
      rw [hmap]
      change (algebraMap (Rat14 F) (Quad b) (algebraMap F (Rat14 F) (a i)) * z i ^ 2).re = _
      simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
        add_zero, z]
      ring
    · change QuadraticAlgebra.imₗ (rad b) 0 (∑ i, algebraMap F (Quad b) (a i) * z i ^ 2) = QuadraticAlgebra.imₗ (rad b) 0 0
      rw [map_sum, map_zero]
      simp only [dotPoly, map_sum, map_mul, hc, Finset.mul_sum] at him
      refine Eq.trans (Finset.sum_congr rfl ?_) him
      intro i _
      rw [hmap]
      change (algebraMap (Rat14 F) (Quad b) (algebraMap F (Rat14 F) (a i)) * z i ^ 2).im = _
      simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
        add_zero, z]
      ring
  intro ha
  have hz0 := ha z hz
  have hu0 : ∀ i, U i = 0 := by
    intro i
    apply IsFractionRing.injective (Poly14 F) (Rat14 F)
    rw [map_zero]
    exact congrArg QuadraticAlgebra.re (congrFun hz0 i)
  exact hu (by simp [normPoly, hu0])

theorem pencil_iff {F : Type} [Field F] [NeZero (2 : F)]
    {a : Fin 15 → F} {b : Fin 16 → F} (ha : Aniso a) (hb : Aniso b) :
    Pencil a b ↔ ¬ Aniso (fun i => algebraMap F (Quad b) (a i)) :=
  ⟨fun h => h.not_aniso hb, fun h => Classical.byContradiction fun e =>
    h (aniso_of_no_pencil ha hb e)⟩

set_option maxHeartbeats 800000 in
theorem no_first_loss_iff :
    ¬ FirstLoss ↔ ∀ (F : Type) [Field F] (f : K₀ →+* F), Reached F f → Aniso (coeff f) := by
  constructor
  · intro h F _ f hist
    induction hist with
    | base => exact generic_anisotropic 15
    | @extend F inst f prior b hb hn ih =>
      have := charZero_stage f
      by_contra bad
      have hm := matrix_of_isotropic (Reached.extend prior b hb) bad
      have hp : Pencil (coeff f) b := (pencil_iff ih hb).mpr bad
      exact h ⟨F, inst, inferInstance, f, b, prior, index_tower prior, ih, hb,
        hm, hp⟩
  · rintro h ⟨F, inst, cz, f, b, prior, _, _, hb, _, hp⟩
    have := notSquare hb
    have ha := h (Quad b) ((algebraMap F (Quad b)).comp f) (Reached.extend prior b hb)
    exact hp.not_aniso hb ha

end Kap15
