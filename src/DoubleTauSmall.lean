import TableBound
import DoubleTau

/-! The same two evaluations in dimensions twelve and eleven. -/
noncomputable section
namespace Kap15.Hilbert.Thirteen
open Kap15.Hilbert.Graded Filter Submodule
open scoped Pointwise

variable {f g r : Seq} {k : ℕ}

theorem fiber_bound (hf : Lead 11 f 2) (hg : Lead 12 g 2)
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
    (ha : ∀ m, 4096 ∣ tau 11 (P m))
    (hb : ∀ n, 4096 ∣ tau 12 (fun m => P m n))
    (base : ∀ n, delta 12 (fun m => P m n) 0 = 2)
    (c r : ℤ) (fiber : ∀ m, delta 11 (P m) 0 = 2*c + m*(4*r)) : False := by
  have hx := tau_mod_two 12 (fun m => tau 11 (P m)) ha
  have hy := tau_mod_two 11 (fun n => tau 12 (fun m => P m n)) hb
  rw [delta_commute 12 (tau 11) P 0, show (fun n => delta 12 (fun m => P m n) 0) =
    (fun _ => (2:ℤ)) from funext base, tau_const, tau_commute 12 (tau 11) P] at hx
  have e : delta 11 (fun n => tau 12 (fun m => P m n)) 0 =
      2^12 * (2*c) - 2^11 * (4*r) :=
    delta_tau 11 12 (fun n m => P m n) (fun m => 2*c + m*(4*r)) _
      fiber (tau_affine 11 (2*c) (4*r))
  rw [e] at hy
  generalize tau 11 (fun n => tau 12 (fun m => P m n)) = u at hx hy
  norm_num at hx hy
  omega


variable {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
variable {V W : Submodule F L}
theorem affine_fiber {Z : Submodule F E} (hv : V.FG) (h1 : 1 ≤ V) (hg : Generates V)
    (hx : Lead 12 (growth V) 2) (hw : Z.FG) (h2 : 1 ≤ Z) (hg' : Generates Z)
    (hy : Lead 11 (growth Z) 2) :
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
  ∃ (c r : ℤ) (N : ℕ), ∀ m ≥ N, Lead 11 (sectionDim W (V^m)) (2*c + m*(4*r))

set_option maxHeartbeats 1200000 in
theorem double_tau (hv : V.FG) (hw : W.FG)
    (x : ComplexData 2 V) (y : ComplexData 1 W)
    (top : ∀ n : ℕ, Lead 12 (sectionDim V (W^n)) 2)
    (low : LowFiber V W) : False := by
  obtain ⟨c,r,R,hr⟩ := low
  obtain ⟨A,hA⟩ := shared_range hv hw 12 2 x
  obtain ⟨B,hB⟩ := shared_range hw hv 11 1 y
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
    change 2^(11+1) ∣ (↑(1:ℕ) : ℤ) * value 11 (sectionDim W (V^(N+m))) N at h
    rw [Nat.cast_one, one_mul] at h
    exact h
  · intro n
    rw [cols]
    have h : (8192 : ℤ) ∣ 2 * value 12 (sectionDim V (W^(N+n))) N := (ha n).2
    change 4096 ∣ value 12 (sectionDim V (W^(N+n))) N
    omega
  · intro n
    rw [cols,delta_shift,Nat.add_zero]
    exact (ha n).1


end Kap15.Hilbert.Thirteen
end
