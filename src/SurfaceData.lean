import SurfaceFrame
import SurfaceFiber
import NormalizedLine
import CliffordComplex

/-! The two Hilbert functions of a line over a finite extension of a chart field. -/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Index Kap15.Hilbert.Graded
open scoped Pointwise

variable {F K L : Type} [Field F] [Field K] [Field L] [CharZero F]
    [Algebra F K] [Algebra K L] [FiniteDimensional K L] [Algebra F L]
    [IsScalarTower F K L]
    {a : Fin 15 → F} {b : Fin 16 → F}
    {X : Submodule F K} {U : Submodule F (RatFunc L)}

theorem extend_power_mul {E T : Type} [Field E] [Field T] [Algebra F E] [Algebra F T]
    [Algebra E T] [IsScalarTower F E T] (V W : Submodule F T) (n : ℕ) :
    extend E (V^n * W) = (extend E V)^n * extend E W := by
  rw [←extend_pow]
  unfold extend
  rw [Submodule.mul_def,span_span_of_tower,span_mul_span]

theorem line_top (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (ht : Lead 14 (growth X) 2)
    {x : Fin 16 → RatFunc L}
    (hV : X.map (IsScalarTower.toAlgHom F K (RatFunc L)).toLinearMap = space F x)
    (hu : U.FG) {z : Fin 15 → RatFunc L}
    (hdim : ∀ n : ℕ, finrank K ((span K (Set.range z)) ^ n * extend K U :
      Submodule K (RatFunc L)) = finrank K L * (n+1)) (n : ℕ) :
    Lead 14 (sectionDim (space F x) (space F z ^ n * U)) (2 * (finrank K L : ℤ) * (n+1)) := by
  have h := section_lead hX h1 hg ht (((space_fg z).pow n).mul hu)
  rw [hV,extend_power_mul,extend_space] at h
  unfold dim space at h
  rw [hdim,Nat.cast_mul,Nat.cast_add,Nat.cast_one,←mul_assoc] at h
  exact h

set_option maxHeartbeats 1650000 in
theorem line_low (ha : Aniso a) (hb : ∀ i, b i ≠ 0) (hd : NoZeroDivisors (EvenAlg a))
    (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (ht : Lead 14 (growth X) 2)
    {x : Fin 16 → RatFunc L}
    (hV : X.map (IsScalarTower.toAlgHom F K (RatFunc L)).toLinearMap = space F x)
    (hx : ∑ i, algebraMap F (RatFunc L) (b i) * x i ^ 2 = 0)
    (hu : U.FG) {z : Fin 15 → RatFunc L} (hl : z (Fin.last 14) = 1)
    (hz : ∑ i, algebraMap F (RatFunc L) (a i) * z i ^ 2 = 0) :
    SurfaceFiber (space F x) (space F z) U := by
  by_cases hi : Function.Injective (MvPolynomial.aeval (R := F) (front (m := 12) z))
  · have ha' := anisotropic_coeff_ne_zero a ha
    haveI := chart_field (m := 12) a ha'
    obtain ⟨p,hp⟩ := standard_embedding (m := 12) ha z hl hz hi
    let E := Chart (m := 12) a
    letI : Algebra E (RatFunc L) := p.toAlgebra
    letI : IsScalarTower F E (RatFunc L) := IsScalarTower.of_algebraMap_eq fun y => (p.commutes y).symm
    let Z := space F (standard (m := 12) a)
    have hZ : Z.FG := space_fg _
    have hZ1 : 1 ≤ Z := space_one (standard_last _)
    have hG : Generates Z := standard_generates
    have h2 : Lead 13 (growth Z) 2 := standard_lead (m := 12) ha'
    have hxx : ∑ i, algebraMap E (RatFunc L) (algebraMap F E (b i)) * x i ^ 2 = 0 := by
      simpa only [← IsScalarTower.algebraMap_apply F E (RatFunc L)] using hx
    obtain ⟨C⟩ := surface_on_chart ha' hb hd hf x hxx
    have hs := surface_fiber hX h1 hg ht hV hZ hZ1 hG h2 hu
    rw [extend_space] at hs
    refine ⟨_,surface_tau (space_fg x) hu.span hs C,?_⟩
    intro m
    have h := section_lead hZ hZ1 hG h2 (((space_fg x).pow m).mul hu)
    have hp' : Z.map (IsScalarTower.toAlgHom F E (RatFunc L)).toLinearMap = space F z := hp
    rw [hp',extend_power_mul,extend_space] at h
    exact h
  · have h0 := dependent_zero (m := 12) (anisotropic_coeff_ne_zero a ha) hl hz hi
    refine ⟨0,Eventually.of_forall ?_,fun m =>
      section_zero (space_fg z) (((space_fg x).pow m).mul hu) h0⟩
    intro m
    change (32768:ℤ) ∣ tau 14 0
    rw [map_zero]
    exact dvd_zero _

end Kap15.Hilbert
