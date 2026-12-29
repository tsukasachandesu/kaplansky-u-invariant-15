import DoubleTauSmall
import Drop13
import ChartParity13
import GeneralDegree
import NormalizePoint
import CliffordComplex13

/-!
# The division case of the thirteen-dimensional step

A point on the smaller form in the chart field of the larger form gives
a family of filtered spaces. The two Hilbert congruences, the degree of
the source, and the parity of the generic curve exclude this family.
-/

noncomputable section
namespace Kap15.Hilbert.Thirteen
open Kap15.Hilbert.Graded Index
open scoped Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L] [CharZero F]

theorem fiber_linear {E : Type} [Field E] [Algebra F E] [Algebra E L] [IsScalarTower F E L]
    {Z : Submodule F E} {V W : Submodule F L}
    (hw : Z.FG) (h1 : 1 ≤ Z) (hg : Generates Z) (hz : Lead 11 (growth Z) 2)
    (hv : V.FG) (hW : Z.map (IsScalarTower.toAlgHom F E L).toLinearMap = W)
    {r N : ℕ} (hr : ∀ n ≥ N, Module.finrank E ((extend E V)^(n+1) : Submodule E L) =
      Module.finrank E ((extend E V)^n : Submodule E L) + 2*r) :
    LowFiber V W := by
  let s : Seq := growth (extend E V)
  let c : ℤ := s N - N * (2*(r:ℤ))
  have he : ∀ n ≥ N, s n = c + n*(2*(r:ℤ)) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => simp [c]
    | succ i hi ih =>
      have h : s (i+1) = s i + 2*r := by
        unfold s growth dim
        exact_mod_cast hr i hi
      rw [h,ih,Nat.cast_succ]
      ring
  refine ⟨c,r,N,fun n hn => ?_⟩
  have h := section_lead hw h1 hg hz (hv.pow n)
  rw [hW,extend_pow, show dim ((extend E V)^n) = c + n*(2*(r:ℤ)) from he n hn] at h
  convert h using 1
  ring

set_option maxHeartbeats 1200000 in
theorem low_fiber {a : Fin 13 → F} {b : Fin 14 → F} (ha : Aniso a)
    (hb : ∀ i, b i ≠ 0) (hd : NoZeroDivisors (OddEven (n := 6) a))
    (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (x : Fin 14 → L) (hx : ∑ i, algebraMap F L (b i) * x i ^ 2 = 0)
    (hx1 : 1 ≤ space F x) (hgen : Generates (space F x))
    (htop : Lead 12 (growth (space F x)) 2)
    (z : Fin 13 → L) (hl : z (Fin.last 12) = 1)
    (hz : ∑ i, algebraMap F L (a i) * z i ^ 2 = 0) :
    LowFiber (space F x) (space F z) := by
  by_cases hi : Function.Injective (MvPolynomial.aeval (R := F) (front (m := 10) z))
  · have ha' := anisotropic_coeff_ne_zero a ha
    haveI := chart_field (m := 10) a ha'
    obtain ⟨p,hp⟩ := standard_embedding (m := 10) ha z hl hz hi
    let E := Chart (m := 10) a
    letI : Algebra E L := p.toAlgebra
    letI : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun y => (p.commutes y).symm
    haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    let Z := space F (standard (m := 10) a)
    have hZ : Z.FG := space_fg _
    have hZ1 : 1 ≤ Z := space_one (standard_last _)
    have hG : Generates Z := standard_generates
    have hg : Lead 11 (growth Z) 2 := standard_lead (m := 10) ha'
    obtain ⟨s,N,hs⟩ := affine_fiber (space_fg x) hx1 hgen htop hZ hZ1 hG hg
    have hr : 2 ∣ s := by
      have hb' : ∀ i, algebraMap F E (b i) ≠ 0 := fun i => (map_ne_zero _).mpr (hb i)
      have hxx : ∑ i, algebraMap E L (algebraMap F E (b i)) * x i ^ 2 = 0 := by
        simpa only [← IsScalarTower.algebraMap_apply F E L] using hx
      rw [extend_space] at hs
      exact Curve.General.curve_degree (N := N) (by decide) hb' (plane_on_chart13 ha' hb hd hf) hxx hs
    obtain ⟨r,rfl⟩ := hr
    exact fiber_linear hZ hZ1 hG hg (space_fg x) hp hs
  · have h0 := dependent_zero (m := 10) (anisotropic_coeff_ne_zero a ha) hl hz hi
    refine ⟨0,0,0,fun n _ => ?_⟩
    simpa only [mul_zero,add_zero] using section_zero (space_fg z) ((space_fg (F := F) x).pow n) h0

set_option maxHeartbeats 1350000 in
theorem division_step {a : Fin 13 → F} {b : Fin 14 → F}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hd : NoZeroDivisors (OddEven (n := 6) a))
    :
    Aniso (fun i => algebraMap F (Chart (m := 11) b) (a i)) := by
  haveI chartField := chart_field (m := 11) b hb
  by_contra bad
  have hd' : ¬ NoZeroDivisors (OddEven (n := 6) (fun i => algebraMap F (Chart (m := 11) b) (a i))) := by
    intro h
    exact bad (anisotropic_of_even_domain _ (fun i => (map_ne_zero _).mpr (ha i)) h)
  have hf := Drop13.frame_of_drop ha hd hd'
  have han : Aniso a := anisotropic_of_even_domain _ ha hd
  obtain ⟨z,hl,hz⟩ := normalize_point (m := 10) han bad
  let x := standard (m := 11) b
  have hx : ∑ i, algebraMap F (Chart (m := 11) b) (b i) * x i ^ 2 = 0 := standard_quad (m := 11) hb
  have h1 : 1 ≤ space F x := space_one (m := 11) (standard_last (m := 11) b)
  have h2 : 1 ≤ space F z := space_one (m := 10) hl
  have ht : Lead 12 (growth (space F x)) 2 := standard_lead (m := 11) hb
  have hg : Generates (space F x) := standard_generates
  have low := low_fiber han hb hd hf x hx h1 hg ht z hl hz
  obtain ⟨X⟩ := complex_b14 ha hd hb hf x hx
  obtain ⟨Y⟩ := complex_a13 ha hd z hz
  apply double_tau (space_fg x) (space_fg z) X Y _ low
  intro n
  exact section_base (space_fg x) h1 hg ht ((space_fg z).pow n)
    (by simpa only [pow_zero] using power_grows h2 (Nat.zero_le n))

end Kap15.Hilbert.Thirteen
end
