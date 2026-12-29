import GeneralQuadric
import CurveChart

/-!
# Specialization on a projective chart

A field-valued point of the affine chart gives a nonzero vector on the
quadric. A linear equation in the coordinates specializes functorially.
-/

namespace Kap15.Curve.General
open Module
variable {D : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
variable {K : Type} [Field K] [Algebra E K]

noncomputable abbrev coords (E : Type) {D : ℕ} [Field E] {L : Type} [Field L] [Algebra E L]
    (x : Fin D → L) : Submodule E L := Submodule.span E (Set.range x)

theorem coords_fg (x : Fin D → L) : (coords E x).FG :=
  Submodule.fg_span (Set.finite_range _)

noncomputable def coord (x : Fin D → L) (i : Fin D) : coords E x :=
  ⟨x i,Submodule.subset_span ⟨i,rfl⟩⟩

noncomputable def tangent (b : Fin D → E) (x : Fin D → L) (u : Fin D → E) :
    coords E x := ∑ i, (b i * u i) • coord x i

noncomputable def specVec (x : Fin D → L) (s : Axis (coords E x)) (φ : s.chart →ₐ[E] K) :
    Fin D → K := fun i => φ (s.linear (coord x i))

variable {x : Fin D → L} (s : Axis (coords E x)) (φ : s.chart →ₐ[E] K)

theorem spec_ne : specVec x s φ ≠ 0 := by
  intro he
  let f := φ.toLinearMap.comp s.linear
  have h : f ⟨s.val,s.mem⟩ = 0 := by
    refine Submodule.span_induction (p := fun y hy => f ⟨y,hy⟩ = 0) ?_ ?_ ?_ ?_ s.mem
    · rintro _ ⟨i,rfl⟩
      exact congrFun he i
    · exact map_zero f
    · intro y z hy hz hfy hfz
      change f (⟨y,hy⟩ + ⟨z,hz⟩) = 0
      rw [map_add,hfy,hfz,add_zero]
    · intro c y hy hfy
      change f (c • ⟨y,hy⟩) = 0
      rw [map_smul,hfy,smul_zero]
  change φ (s.linear ⟨s.val,s.mem⟩) = 0 at h
  rw [s.linear_self,map_one] at h
  exact one_ne_zero h

theorem tangent_eval (b u : Fin D → E) :
    φ (s.linear (tangent b x u)) =
      polar (fun i => algebraMap E K (b i)) (fun i => algebraMap E K (u i))
        (specVec x s φ) := by
  simp only [tangent,map_sum,map_smul,Algebra.smul_def,map_mul,AlgHom.commutes,polar,specVec]

theorem tangent_prop (b u z : Fin D → E) (c : K)
    (he : specVec x s φ = c • (fun i => algebraMap E K (u i))) :
    φ (s.linear (tangent b x z)) = c * algebraMap E K (polar b z u) := by
  rw [tangent_eval,he,polar_scale]
  simp only [polar,map_sum,map_mul]

theorem spec_quad {b : Fin D → E}
    (hx : (∑ i, algebraMap E L (b i) * x i ^ 2) = 0) :
    (∑ i, algebraMap E K (b i) * specVec x s φ i ^ 2) = 0 := by
  have h : (∑ i, algebraMap E s.chart (b i) * (s.linear (coord x i)) ^ 2) = 0 := by
    apply (show Function.Injective (s.chart.val : s.chart →ₐ[E] L) from fun _ _ e => Subtype.ext e)
    simp only [map_sum,map_mul,AlgHom.commutes,map_pow,map_zero]
    change (∑ i, algebraMap E L (b i) * (x i / s.val) ^ 2) = 0
    simp only [div_pow,←mul_div_assoc,←Finset.sum_div,hx,zero_div]
  simpa only [map_sum,map_mul,AlgHom.commutes,map_pow,map_zero,specVec] using congrArg φ h

end Kap15.Curve.General
