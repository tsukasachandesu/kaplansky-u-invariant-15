import SurfaceFrameN
import SurfaceData

/-!
# Filtered families after the first drop of the Clifford index

If a fifteen-form is anisotropic with division even Clifford algebra,
small families over the chart satisfy the stronger parity congruence.
-/
noncomputable section
namespace Kap15.Hilbert
open Module Filter Submodule Index Kap15.Hilbert.Graded
open scoped Pointwise

variable {F K T : Type} [Field F] [Field K] [Field T] [CharZero F]
    [Algebra F K] [Algebra K T] [Algebra F T] [IsScalarTower F K T]
    {a : Fin 15 → F} {b : Fin 16 → F}
    {X : Submodule F K} {U : Submodule F T} {k : ℕ}

/-- Only the growth estimate from changing the field of scalars. -/
def SwitchBound (s t k : ℕ) (F K T : Type) [Field F] [Field K] [Field T]
    [Algebra F K] [Algebra K T] [Algebra F T] [IsScalarTower F K T] : Prop :=
  ∀ {E : Type} [Field E] [Algebra F E] [Algebra E T] [IsScalarTower F E T]
    {X : Submodule F K} {Z : Submodule F E} {V W U : Submodule F T},
    X.FG → 1 ≤ X → Generates X → Lead s (growth X) 2 →
    X.map (IsScalarTower.toAlgHom F K T).toLinearMap = V →
    Z.FG → 1 ≤ Z → Generates Z → Lead t (growth Z) 2 →
    Z.map (IsScalarTower.toAlgHom F E T).toLinearMap = W →
    U.FG → TailDeg k (sectionDim (extend K W) (extend K U)) →
      TailDeg (k+1) (sectionDim (extend E V) (extend E U))

theorem support_top (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (ht : Lead 14 (growth X) 2)
    {V W : Submodule F T}
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = V)
    (hw : W.FG) (hu : U.FG) (n : ℕ) :
    Lead 14 (sectionDim V (W ^ n * U)) (2 * sectionDim (extend K W) (extend K U) n) := by
  have h := section_lead hX h1 hg ht ((hw.pow n).mul hu)
  rw [hV,extend_power_mul] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem support_low (hdim : k ≤ 3) (bound : SwitchBound 14 13 (k+1) F K T)
    (ha : Aniso a) (hb : ∀ i, b i ≠ 0) (hd : NoZeroDivisors (EvenAlg a))
    (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (ht : Lead 14 (growth X) 2)
    {x : Fin 16 → T}
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = space F x)
    (hx : ∑ i, algebraMap F T (b i) * x i ^ 2 = 0)
    (hu : U.FG) {z : Fin 15 → T} (hl : z (Fin.last 14) = 1)
    (hz : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0)
    (hdeg : TailDeg (k+1) (sectionDim (extend K (space F z)) (extend K U))) :
    SurfaceFiber (space F x) (space F z) U := by
  by_cases hi : Function.Injective (MvPolynomial.aeval (R := F) (front (m := 12) z))
  · have ha' := anisotropic_coeff_ne_zero a ha
    haveI := chart_field (m := 12) a ha'
    obtain ⟨p,hp⟩ := standard_embedding (m := 12) ha z hl hz hi
    let E := Chart (m := 12) a
    letI : Algebra E T := p.toAlgebra
    letI : IsScalarTower F E T := IsScalarTower.of_algebraMap_eq fun y => (p.commutes y).symm
    let Z := space F (standard (m := 12) a)
    have hZ : Z.FG := space_fg _
    have hZ1 : 1 ≤ Z := space_one (standard_last _)
    have hG : Generates Z := standard_generates
    have h2 : Lead 13 (growth Z) 2 := standard_lead (m := 12) ha'
    have hxx : ∑ i, algebraMap E T (algebraMap F E (b i)) * x i ^ 2 = 0 := by
      simpa only [← IsScalarTower.algebraMap_apply F E T] using hx
    obtain ⟨C⟩ := surfaceN_on_chart (show k+1+1 ≤ 5 by omega) ha' hb hd hf x hxx
    have hp' : Z.map (IsScalarTower.toAlgHom F E T).toLinearMap = space F z := hp
    have hs := bound (E := E) hX h1 hg ht hV hZ hZ1 hG h2 hp' hu hdeg
    rw [extend_space] at hs
    refine ⟨_,fiber_congruence (by omega) (space_fg x) hu.span hs C,?_⟩
    intro m
    have h := section_lead hZ hZ1 hG h2 (((space_fg x).pow m).mul hu)
    rw [hp',extend_power_mul,extend_space] at h
    exact h
  · have h0 := dependent_zero (m := 12) (anisotropic_coeff_ne_zero a ha) hl hz hi
    refine ⟨0,Eventually.of_forall ?_,fun m =>
      section_zero (space_fg z) (((space_fg x).pow m).mul hu) h0⟩
    intro m
    change (32768:ℤ) ∣ tau 14 0
    rw [map_zero]
    exact dvd_zero _

set_option maxHeartbeats 1600000 in
theorem support_generic (hdim : k ≤ 3) (bound : SwitchBound 14 13 (k+1) F K T)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (x : Fin 16 → K) (hx : ∑ i, algebraMap F K (b i) * x i ^ 2 = 0)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x)) (ht : Lead 14 (growth (space F x)) 2)
    (z : Fin 15 → T) (hl : z (Fin.last 14) = 1)
    (hz : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0)
    (hu : U.FG) (hdeg : TailDeg (k+1) (sectionDim (extend K (space F z)) (extend K U))) :
    EvenSection k (sectionDim (extend K (space F z)) (extend K U)) := by
  let p := IsScalarTower.toAlgHom F K T
  let y := fun i => p (x i)
  have hmap : (space F x).map p.toLinearMap = space F y := by
    rw [space, Submodule.map_span, ← Set.range_comp]
    rfl
  have hy : ∑ i, algebraMap F T (b i) * y i ^ 2 = 0 := by
    have he := congrArg p hx
    simpa only [map_sum,map_mul,map_pow,map_zero,AlgHom.commutes,y] using he
  have low := support_low hdim bound (anisotropic_of_even_domain a ha hd) hb hd hf
    (space_fg x) h1 hg ht hmap hy hu hl hz hdeg
  obtain ⟨A⟩ := complex_b ha hd hb hf y hy
  obtain ⟨B⟩ := complex_a ha hd z hz
  apply EvenSection.lower (l := 13) _ hdeg (by omega)
  exact double_fiber (space_fg y) (space_fg z) hu A B _
    (support_top (space_fg x) h1 hg ht hmap (space_fg z) hu) low

end Kap15.Hilbert
