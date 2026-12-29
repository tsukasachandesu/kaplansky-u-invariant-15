import FiberSmall
import SurfaceFrameSmall
import DivisionStep13

/-! Parity of the section dimensions of families up to dimension two on the residual quadric. -/
noncomputable section
namespace Kap15.Hilbert.Thirteen
open Module Filter Submodule Index Kap15.Hilbert.Graded
open scoped Pointwise

variable {F K T : Type} [Field F] [Field K] [Field T] [CharZero F]
    [Algebra F K] [Algebra K T] [Algebra F T] [IsScalarTower F K T]
    {a : Fin 13 → F} {b : Fin 14 → F}
    {X : Submodule F K} {U : Submodule F T} {k : ℕ}

theorem support_top (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (ht : Lead 12 (growth X) 2)
    {V W : Submodule F T}
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = V)
    (hw : W.FG) (hu : U.FG) (n : ℕ) :
    Lead 12 (sectionDim V (W ^ n * U)) (2 * sectionDim (extend K W) (extend K U) n) := by
  have h := section_lead hX h1 hg ht ((hw.pow n).mul hu)
  rw [hV,extend_power_mul] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem support_low (hdim : k ≤ 2) (bound : SwitchBound 12 11 (k+1) F K T)
    (ha : Aniso a) (hb : ∀ i, b i ≠ 0) (hd : NoZeroDivisors (OddEven (n := 6) a))
    (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X) (ht : Lead 12 (growth X) 2)
    {x : Fin 14 → T}
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = space F x)
    (hx : ∑ i, algebraMap F T (b i) * x i ^ 2 = 0)
    (hu : U.FG) {z : Fin 13 → T} (hl : z (Fin.last 12) = 1)
    (hz : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0)
    (hdeg : TailDeg (k+1) (sectionDim (extend K (space F z)) (extend K U))) :
    SurfaceFiber (space F x) (space F z) U := by
  by_cases hi : Function.Injective (MvPolynomial.aeval (R := F) (front (m := 10) z))
  · have ha' := anisotropic_coeff_ne_zero a ha
    haveI := chart_field (m := 10) a ha'
    obtain ⟨p,hp⟩ := standard_embedding (m := 10) ha z hl hz hi
    let E := Chart (m := 10) a
    letI : Algebra E T := p.toAlgebra
    letI : IsScalarTower F E T := IsScalarTower.of_algebraMap_eq fun y => (p.commutes y).symm
    let Z := space F (standard (m := 10) a)
    have hZ : Z.FG := space_fg _
    have hZ1 : 1 ≤ Z := space_one (standard_last _)
    have hG : Generates Z := standard_generates
    have h2 : Lead 11 (growth Z) 2 := standard_lead (m := 10) ha'
    have hxx : ∑ i, algebraMap E T (algebraMap F E (b i)) * x i ^ 2 = 0 := by
      simpa only [← IsScalarTower.algebraMap_apply F E T] using hx
    obtain ⟨C⟩ := surfaceN_on_chart (show k+1+1 ≤ 4 by omega) ha' hb hd hf x hxx
    have hp' : Z.map (IsScalarTower.toAlgHom F E T).toLinearMap = space F z := hp
    have hs := bound (E := E) hX h1 hg ht hV hZ hZ1 hG h2 hp' hu hdeg
    rw [extend_space] at hs
    refine ⟨_,fiber_congruence (by omega) (space_fg x) hu.span hs C,?_⟩
    intro m
    have h := section_lead hZ hZ1 hG h2 (((space_fg x).pow m).mul hu)
    rw [hp',extend_power_mul,extend_space] at h
    exact h
  · have h0 := dependent_zero (m := 10) (anisotropic_coeff_ne_zero a ha) hl hz hi
    refine ⟨0,Eventually.of_forall ?_,fun m =>
      section_zero (space_fg z) (((space_fg x).pow m).mul hu) h0⟩
    intro m
    change (8192:ℤ) ∣ tau 12 0
    rw [map_zero]
    exact dvd_zero _

set_option maxHeartbeats 1600000 in
theorem support_generic (hdim : k ≤ 2) (bound : SwitchBound 12 11 (k+1) F K T)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a)) (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (x : Fin 14 → K) (hx : ∑ i, algebraMap F K (b i) * x i ^ 2 = 0)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x)) (ht : Lead 12 (growth (space F x)) 2)
    (z : Fin 13 → T) (hl : z (Fin.last 12) = 1)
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
  obtain ⟨A⟩ := complex_b14 ha hd hb hf y hy
  obtain ⟨B⟩ := complex_a13 ha hd z hz
  apply EvenSection.lower (l := 11) _ hdeg (by omega)
  exact double_fiber (space_fg y) (space_fg z) hu A B _
    (support_top (space_fg x) h1 hg ht hmap (space_fg z) hu) low

set_option maxHeartbeats 1300000 in
theorem parity_over (hdim : k ≤ 2) (bound : AllBounds 12 11 (k+1) F K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a)) (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (ha' : Aniso (fun i => algebraMap F K (a i)))
    (x : Fin 14 → K) (hx : ∑ i, algebraMap F K (b i) * x i ^ 2 = 0)
    (h1 : 1 ≤ space F x) (hg : Generates (space F x)) (ht : Lead 12 (growth (space F x)) 2) :
    GrowthParity k (fun i => algebraMap F K (a i)) := by
  intro T _ _ w hw he U hu hdeg
  let : Algebra F T := Algebra.compHom T (algebraMap F K)
  let : IsScalarTower F K T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨A,hA,rfl⟩ := lift_space F hu
  obtain ⟨z,hl,hz,hs⟩ := normalize_section ha' hw he (Fin.last 12)
  have he' : ∑ i, algebraMap F T (a i) * z i ^ 2 = 0 := hz
  rw [← hs,←extend_space (F := F)] at hdeg ⊢
  exact support_generic hdim (bound T) ha hb hd hf x hx h1 hg ht z hl he' hA hdeg

theorem parity_division {a : Fin 13 → F} (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (OddEven (n := 6) a))
    (k : ℕ) : GrowthParity k a := by
  intro T _ _ x _ hx U hu hdeg
  obtain ⟨cpl⟩ := complex_a13 ha hd x hx
  obtain ⟨r,hr⟩ := hdeg.exists_lead
  have h := complex_tau cpl (space_fg x) hu hr
  simpa only [EvenSection,space,Nat.cast_one,one_mul] using h

set_option maxHeartbeats 1500000 in
theorem growth_two (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a))
    [Fact (∀ t : ChartFrac F 11, t ^ 2 ≠ radicand (m := 11) b + 0*t)] :
    GrowthParity 2 (fun i => algebraMap F (Chart (m := 11) b) (a i)) := by
  by_cases hd' : NoZeroDivisors (OddEven (n := 6) (fun i => algebraMap F (Chart (m := 11) b) (a i)))
  · exact parity_division (fun i => (map_ne_zero _).mpr (ha i)) hd' 2
  have hf := Drop13.frame_of_drop ha hd hd'
  exact parity_over (by decide) (all_bounds 11 3) ha hb hd hf (division_step ha hb hd)
    (standard (m := 11) b) (standard_quad (m := 11) hb) (space_one (standard_last (m := 11) b))
    (standard_generates (m := 11) (a := b)) (standard_lead (m := 11) hb)

#print axioms growth_two
end Kap15.Hilbert.Thirteen
