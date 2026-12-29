import NineComplex
import TableBound
import DoubleTau
import GeneralDegree
import NormalizePoint

/-! The same two evaluations in dimensions eight and seven. -/
noncomputable section
namespace Kap15.Hilbert.Nine
open Kap15.Hilbert.Graded Filter Submodule
open scoped Pointwise

variable {f g r : Seq} {k : ℕ}

theorem fiber_bound (hf : Lead 7 f 2) (hg : Lead 8 g 2)
    (hr : PolyTail r) (hf0 : ∀ i, 0 ≤ f i) (hr0 : ∀ i, 0 ≤ r i)
    (hk : 0 < k) (hl : ∀ i, r i * f i ≤ g (k*i)) :
    TailDeg 2 r := by
  have hpoly : PolyTail (delta 2 r) := hr.difference.difference
  rcases hpoly.sign with p | z | n
  · have hx := hf.times_arg.times_arg
    have hy := tail_iff.mp (((hg.stride hk).scale 3).next)
    have hcomp : ∀ᶠ i : ℕ in atTop, (i:ℤ) * (i * f i) ≤ 3 * g (k*i) := by
      filter_upwards [eventual_square p] with i hi
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hi (hf0 i)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hl i) (by decide))
    have h := hx.positive_compare hy hcomp
    norm_num at h
  · exact tail_iff.mpr z
  · obtain ⟨i,hi,hj⟩ := (n.and (hr.nonneg (Eventually.of_forall hr0) 2)).exists
    exact (not_lt.mpr hj hi).elim


theorem obstruction (P : ℕ → Seq)
    (ha : ∀ m, 256 ∣ tau 7 (P m))
    (hb : ∀ n, 256 ∣ tau 8 (fun m => P m n))
    (base : ∀ n, delta 8 (fun m => P m n) 0 = 2)
    (c r : ℤ) (fiber : ∀ m, delta 7 (P m) 0 = 2*c + m*(4*r)) : False := by
  have hx := tau_mod_two 8 (fun m => tau 7 (P m)) ha
  have hy := tau_mod_two 7 (fun n => tau 8 (fun m => P m n)) hb
  rw [delta_commute 8 (tau 7) P 0, show (fun n => delta 8 (fun m => P m n) 0) =
    (fun _ => (2:ℤ)) from funext base, tau_const, tau_commute 8 (tau 7) P] at hx
  have e : delta 7 (fun n => tau 8 (fun m => P m n)) 0 =
      2^8 * (2*c) - 2^7 * (4*r) :=
    delta_tau 7 8 (fun n m => P m n) (fun m => 2*c + m*(4*r)) _
      fiber (tau_affine 7 (2*c) (4*r))
  rw [e] at hy
  generalize tau 7 (fun n => tau 8 (fun m => P m n)) = u at hx hy
  norm_num at hx hy
  omega


variable {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
variable {V W : Submodule F L}
theorem affine_fiber {Z : Submodule F E} (hv : V.FG) (h1 : 1 ≤ V) (hg : Generates V)
    (hx : Lead 8 (growth V) 2) (hw : Z.FG) (h2 : 1 ≤ Z) (hg' : Generates Z)
    (hy : Lead 7 (growth Z) 2) :
    ∃ (s N : ℕ), ∀ n ≥ N,
      Module.finrank E ((extend E V)^(n+1) : Submodule E L) =
        Module.finrank E ((extend E V)^n : Submodule E L) + s := by
  let p := IsScalarTower.toAlgHom F E L
  let W := Z.map p.toLinearMap
  obtain ⟨k,hk,hl⟩ := diagonal_upper hv h1 hg (hw.map p.toLinearMap)
  have hb : ∀ n, growth (extend E V) n * growth Z n ≤ growth V (k*n) := by
    intro n
    have t := section_lower hw h2 hg' (hv.pow n) n
    rw [extend_pow] at t
    exact t.trans (hl n)
  have hr := polynomial_growth (show (extend E V).FG from hv.span)
  have hc := fiber_bound hy hx hr (fun i => Int.natCast_nonneg _) (fun i => Int.natCast_nonneg _) hk hb
  obtain ⟨s,N,h⟩ := linear_region hc (fun i => Int.natCast_nonneg _)
  refine ⟨s,N,fun n hn => ?_⟩
  have eq := h n hn
  unfold growth dim at eq
  exact_mod_cast eq


def LowFiber (V W : Submodule F L) : Prop :=
  ∃ (c r : ℤ) (N : ℕ), ∀ m ≥ N, Lead 7 (sectionDim W (V^m)) (2*c + m*(4*r))

set_option maxHeartbeats 1200000 in
theorem double_tau (hv : V.FG) (hw : W.FG)
    (x : ComplexData 2 V) (y : ComplexData 1 W)
    (top : ∀ n : ℕ, Lead 8 (sectionDim V (W^n)) 2)
    (low : LowFiber V W) : False := by
  obtain ⟨c,r,R,hr⟩ := low
  obtain ⟨A,hA⟩ := shared_range hv hw 8 2 x
  obtain ⟨B,hB⟩ := shared_range hw hv 7 1 y
  let N := max R (max A B)
  let P : ℕ → Seq := fun m n => sectionDim W (V^(N+m)) (N+n)
  have ha (m : ℕ) := hA (N+m) (by unfold N; omega) N (by unfold N; omega) 2 (top (N+m))
  have hb (m : ℕ) := hB (N+m) (by unfold N; omega) N (by unfold N; omega) _
    (hr (N+m) (by unfold N; omega))
  have rows (m : ℕ) : P m = fun n => sectionDim W (V^(N+m)) (N+n) := rfl
  have cols (n : ℕ) : (fun m => P m n) = fun m => sectionDim V (W^(N+n)) (N+m) := by
    ext m
    unfold P sectionDim
    rw [mul_comm]
  apply obstruction P _ _ _ (c + 2*N*r) r
  · intro m
    rw [rows,delta_shift,Nat.add_zero,(hb m).1]
    push_cast
    ring
  · intro m
    rw [rows]
    have h := (hb m).2
    change 2^(7+1) ∣ (↑(1:ℕ) : ℤ) * value 7 (sectionDim W (V^(N+m))) N at h
    rw [Nat.cast_one, one_mul] at h
    exact h
  · intro n
    rw [cols]
    have h : (512 : ℤ) ∣ 2 * value 8 (sectionDim V (W^(N+n))) N := (ha n).2
    change 256 ∣ value 8 (sectionDim V (W^(N+n))) N
    omega
  · intro n
    rw [cols,delta_shift,Nat.add_zero]
    exact (ha n).1


end Kap15.Hilbert.Nine
end

/-!
# The division case of the nine-dimensional step

A point on the smaller form in the chart field of the larger form gives
a family of filtered spaces. The two Hilbert congruences, the degree of
the source, and the parity of the generic curve exclude this family.
-/

noncomputable section
namespace Kap15.Hilbert.Nine
open Kap15.Hilbert.Graded Index
open scoped Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L] [CharZero F]

theorem fiber_linear {E : Type} [Field E] [Algebra F E] [Algebra E L] [IsScalarTower F E L]
    {Z : Submodule F E} {V W : Submodule F L}
    (hw : Z.FG) (h1 : 1 ≤ Z) (hg : Generates Z) (hz : Lead 7 (growth Z) 2)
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
theorem low_fiber {a : Fin 9 → F} {b : Fin 10 → F} (ha : Aniso a)
    (hb : ∀ i, b i ≠ 0) (hd : NoZeroDivisors (OddEven (n := 4) a))
    (hf : Frame (A := OddEven (n := 4) a) (Drop9.weights b))
    (x : Fin 10 → L) (hx : ∑ i, algebraMap F L (b i) * x i ^ 2 = 0)
    (hx1 : 1 ≤ space F x) (hgen : Generates (space F x))
    (htop : Lead 8 (growth (space F x)) 2)
    (z : Fin 9 → L) (hl : z (Fin.last 8) = 1)
    (hz : ∑ i, algebraMap F L (a i) * z i ^ 2 = 0) :
    LowFiber (space F x) (space F z) := by
  by_cases hi : Function.Injective (MvPolynomial.aeval (R := F) (front (m := 6) z))
  · have ha' := anisotropic_coeff_ne_zero a ha
    haveI := chart_field (m := 6) a ha'
    obtain ⟨p,hp⟩ := standard_embedding (m := 6) ha z hl hz hi
    let E := Chart (m := 6) a
    letI : Algebra E L := p.toAlgebra
    letI : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun y => (p.commutes y).symm
    haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    let Z := space F (standard (m := 6) a)
    have hZ : Z.FG := space_fg _
    have hZ1 : 1 ≤ Z := space_one (standard_last _)
    have hG : Generates Z := standard_generates
    have hg : Lead 7 (growth Z) 2 := standard_lead (m := 6) ha'
    obtain ⟨s,N,hs⟩ := affine_fiber (space_fg x) hx1 hgen htop hZ hZ1 hG hg
    have hr : 2 ∣ s := by
      have hb' : ∀ i, algebraMap F E (b i) ≠ 0 := fun i => (map_ne_zero _).mpr (hb i)
      have hxx : ∑ i, algebraMap E L (algebraMap F E (b i)) * x i ^ 2 = 0 := by
        simpa only [← IsScalarTower.algebraMap_apply F E L] using hx
      rw [extend_space] at hs
      exact Curve.General.curve_degree (N := N) (by decide) hb' (plane_on_chart9 ha' hb hd hf) hxx hs
    obtain ⟨r,rfl⟩ := hr
    exact fiber_linear hZ hZ1 hG hg (space_fg x) hp hs
  · have h0 := dependent_zero (m := 6) (anisotropic_coeff_ne_zero a ha) hl hz hi
    refine ⟨0,0,0,fun n _ => ?_⟩
    simpa only [mul_zero,add_zero] using section_zero (space_fg z) ((space_fg (F := F) x).pow n) h0

set_option maxHeartbeats 1350000 in
theorem division_step {a : Fin 9 → F} {b : Fin 10 → F}
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) (hd : NoZeroDivisors (OddEven (n := 4) a))
    :
    Aniso (fun i => algebraMap F (Chart (m := 7) b) (a i)) := by
  haveI chartField := chart_field (m := 7) b hb
  by_contra bad
  have hd' : ¬ NoZeroDivisors (OddEven (n := 4) (fun i => algebraMap F (Chart (m := 7) b) (a i))) := by
    intro h
    exact bad (anisotropic_of_even_domain _ (fun i => (map_ne_zero _).mpr (ha i)) h)
  have hf := Drop9.frame_of_drop ha hd hd'
  have han : Aniso a := anisotropic_of_even_domain _ ha hd
  obtain ⟨z,hl,hz⟩ := normalize_point (m := 6) han bad
  let x := standard (m := 7) b
  have hx : ∑ i, algebraMap F (Chart (m := 7) b) (b i) * x i ^ 2 = 0 := standard_quad (m := 7) hb
  have h1 : 1 ≤ space F x := space_one (m := 7) (standard_last (m := 7) b)
  have h2 : 1 ≤ space F z := space_one (m := 6) hl
  have ht : Lead 8 (growth (space F x)) 2 := standard_lead (m := 7) hb
  have hg : Generates (space F x) := standard_generates
  have low := low_fiber han hb hd hf x hx h1 hg ht z hl hz
  obtain ⟨X⟩ := complex_b10 ha hd hb hf x hx
  obtain ⟨Y⟩ := complex_a9 ha hd z hz
  apply double_tau (space_fg x) (space_fg z) X Y _ low
  intro n
  exact section_base (space_fg x) h1 hg ht ((space_fg z).pow n)
    (by simpa only [pow_zero] using power_grows h2 (Nat.zero_le n))

end Kap15.Hilbert.Nine
end

