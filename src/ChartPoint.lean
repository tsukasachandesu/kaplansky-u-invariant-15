import QuadGrowth
import ChartOfCoords

/-! The chart point, its power filtration, and its growth. -/
noncomputable section
namespace Kap15.Hilbert
open Submodule MvPolynomial
open scoped Pointwise

variable {F : Type} [Field F] {m : ℕ}
variable {a : Fin (m+3) → F}
  [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand a + 0*r)]

def inclusion (a : Fin (m+3) → F) : ChartPoly F m →ₐ[F] Chart a :=
  (IsScalarTower.toAlgHom F (ChartFrac F m) (Chart a)).comp
    (IsScalarTower.toAlgHom F (ChartPoly F m) (ChartFrac F m))

def standard (a : Fin (m+3) → F) : Fin (m+3) → Chart a :=
  Fin.snoc (α := fun _ => Chart a)
    (Fin.snoc (α := fun _ => Chart a) (fun i => inclusion a (X i)) QuadraticAlgebra.omega) 1

@[simp] theorem standard_last (a : Fin (m+3) → F) :
    standard a (Fin.last (m+2)) = 1 := by simp [standard]

@[simp] theorem standard_root (a : Fin (m+3) → F) :
    standard a (Fin.castSucc (Fin.last (m+1))) = QuadraticAlgebra.omega := by
  simp [standard]

@[simp] theorem standard_front (a : Fin (m+3) → F) (i : Fin (m+1)) :
    standard a i.castSucc.castSucc = inclusion a (X i) := by
  simp [standard]

theorem standard_quad (ha : ∀ i, a i ≠ 0) :
    ∑ i, algebraMap F (Chart a) (a i) * standard a i ^ 2 = 0 := by
  let j := Fin.castSucc (Fin.last (m+1))
  have hn : algebraMap F (ChartFrac F m) (a j) ≠ 0 := (map_ne_zero _).mpr (ha j)
  have ho : (QuadraticAlgebra.omega : Chart a)^2 =
      algebraMap (ChartFrac F m) (Chart a) (radicand a) := by
    simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap
      (a := radicand a) (b := (0 : ChartFrac F m)))
  have he : ∀ c : F, algebraMap (ChartFrac F m) (Chart a) (algebraMap F (ChartFrac F m) c)
      = algebraMap F (Chart a) c := fun _ => rfl
  have hx : ∀ i : Fin (m+1), algebraMap (ChartFrac F m) (Chart a)
      (algebraMap (ChartPoly F m) (ChartFrac F m) (X i)) = inclusion a (X i) := fun _ => rfl
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [standard_last, standard_root, standard_front, one_pow, mul_one]
  rw [ho]
  have hrad : (∑ i : Fin (m+1), algebraMap F (ChartFrac F m) (a i.castSucc.castSucc) *
      (algebraMap (ChartPoly F m) (ChartFrac F m) (X i))^2) +
      algebraMap F (ChartFrac F m) (a j) * radicand a +
      algebraMap F (ChartFrac F m) (a (Fin.last (m+2))) = 0 := by
    unfold radicand
    rw [← mul_assoc (algebraMap F (ChartFrac F m) (a j)), mul_neg, mul_inv_cancel₀ hn]
    ring
  have hm := congrArg (algebraMap (ChartFrac F m) (Chart a)) hrad
  simpa only [map_add,map_mul,map_sum,map_pow,he,hx,map_zero] using hm

theorem eval_standard (a : Fin (m+3) → F) :
    MvPolynomial.aeval (R := F) (front (standard a)) = inclusion a := by
  ext i : 1
  rw [MvPolynomial.aeval_X]
  exact standard_front a i

theorem inc_inj : Function.Injective (inclusion a) := by
  intro p q h
  apply IsFractionRing.injective (ChartPoly F m) (ChartFrac F m)
  exact (algebraMap (ChartFrac F m) (Chart a)).injective h

variable (a) in
theorem standard_base :
    affine F (front (standard a)) =
      (pieces F (Finset.univ : Finset (Fin (m+1)))).map (inclusion a).toLinearMap := by
  rw [← affine_map, eval_standard]

theorem standard_lead (ha : ∀ i, a i ≠ 0) :
    Lead (m+1) (growth (space F (standard a))) 2 := by
  have he : Function.Injective (MvPolynomial.aeval (R := F) (front (standard a))) :=
    by rw [eval_standard]; exact inc_inj
  have hg := affine_independent _ he
  rw [Fintype.card_fin] at hg
  rw [space_split (standard_last a)]
  apply quad_growth (affine_fg _) hg (root_square ha (standard_last a) (standard_quad ha))
  · intro h
    rw [rootCoord, standard_root] at h
    exact one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : ChartFrac F m) = 0)
  · intro n
    rw [standard_base, ← Submodule.map_pow, ← Submodule.map_pow]
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨p,hp,e⟩ := hv.1
    obtain ⟨w,⟨q,hq,hq'⟩,ew⟩ := mem_span_singleton_mul.mp hv.2
    rw [← hq', ← e, rootCoord, standard_root] at ew
    have re := congrArg QuadraticAlgebra.re ew
    change ((QuadraticAlgebra.omega : Chart a) *
      (algebraMap (ChartFrac F m) (Chart a) ((algebraMap (ChartPoly F m) (ChartFrac F m)) q))).re =
      (algebraMap (ChartFrac F m) (Chart a) ((algebraMap (ChartPoly F m) (ChartFrac F m)) p)).re at re
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
      add_zero] at re
    rw [← e]
    change algebraMap (ChartFrac F m) (Chart a) (algebraMap (ChartPoly F m) (ChartFrac F m) p) = 0
    rw [← re, map_zero]

theorem space_image {L : Type} [Field L] [Algebra F L] {n : ℕ} (x : Fin n → Chart a)
    (p : Chart a →ₐ[F] L) :
    (space F x).map p.toLinearMap = space F (fun i => p (x i)) := by
  rw [space, Submodule.map_span, ← Set.range_comp]
  rfl

theorem standard_embedding {L : Type} [Field L] [Algebra F L] (ha : Aniso a)
    (z : Fin (m+3) → L) (hl : z (Fin.last (m+2)) = 1)
    (hz : ∑ i, algebraMap F L (a i) * z i ^2 = 0)
    (hi : Function.Injective (MvPolynomial.aeval (R := F) (front z))) :
    ∃ p : Chart a →ₐ[F] L, (space F (standard a)).map p.toLinearMap = space F z := by
  obtain ⟨p,hf,hr⟩ := chart_of_coords ha z hl hz hi
  refine ⟨p, ?_⟩
  rw [space_image]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [standard_last, map_one, hl]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [standard_root, hr]
  · rw [standard_front]
    exact hf k

end Kap15.Hilbert
end
