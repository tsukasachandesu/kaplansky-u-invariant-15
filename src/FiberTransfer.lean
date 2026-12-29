import TailTau
import TailComplexN
import DoubleSurface

/-! The congruence transferred to a general filtered subspace at the generic point. -/
namespace Kap15.Hilbert
open Kap15.Hilbert.Graded Filter
open scoped Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L]

set_option maxHeartbeats 900000 in
theorem tail_complex_tauN {j : ℕ} {V U : Submodule F L} {k d : ℕ} {a : ℤ}
    (data : TailComplexN j k V) (hv : V.FG) (hu : U.FG)
    (h : Lead d (sectionDim V U) a) (hdeg : TailDeg j (sectionDim V U)) :
    ∀ᶠ i in atTop, 2^(d+1) ∣ (k:ℤ) * value d (sectionDim V U) i := by
  obtain ⟨M, T, D, fg, rank, action, div, sub, sup⟩ := data
  let f := D.restrictScalars F
  let B : ℕ → Submodule F L := fun i => V^i * U
  have hb : ∀ i, (B i).FG := fun i => (hv.pow i).mul hu
  have hsucc : ∀ i, B (i+1) = V * B i := fun i => by
    simp only [B, pow_succ', mul_assoc]
  have hT : ∀ i, T (B i) = V^i • T U := by
    intro i
    induction i with
    | zero =>
      simp only [B, pow_zero, one_mul, Submodule.one_smul]
    | succ i ih =>
      rw [hsucc, action, ih, pow_succ', Graded.mul_action]
  let r : Seq := fun i => dim ((T (B i)).map f)
  have hr : PolyTail r := by
    have e : r = (fun i => dim (V^i • (T U).map f)) := by
      funext i
      unfold r f
      rw [hT, map_action]
    rw [e]
    exact power_degrees hv ((fg U hu).map f)
  have hd : ∀ i, dim (T (B i)) = 16384 * k * sectionDim V U i := by
    intro i
    unfold dim sectionDim
    rw [rank _ (hb i)]
    simp only [B, dim, Nat.cast_mul, Nat.cast_ofNat]
  apply tail_exact_range h hr
  · exact fun i => Int.natCast_nonneg _
  · intro i
    rw [← hd i]
    letI := Module.Finite.iff_fg.mpr (fg _ (hb i))
    unfold r dim
    exact_mod_cast Submodule.finrank_map_le f (T (B i))
  · filter_upwards [div U hu hdeg] with i hi
    unfold r dim
    exact_mod_cast hi
  · obtain ⟨n,hn⟩ := shift_kernel V hv (fg U hu) D
    refine eventually_atTop.mpr ⟨n, ?_⟩
    intro i hi
    have key : T (B (i+1)) ⊓ LinearMap.ker f = (T (B i)).map f := by
      refine le_antisymm ?_ (by rw [hsucc]; exact sub _)
      rw [hT (i+1), hn i hi, ← hT i]
      exact sup _
    rw [← hd (i+1), ← rank_nullity f (T (B (i+1))) (fg _ (hb (i+1))), key, add_comm]


theorem fiber_congruence {D : ℕ} (hD : D ≤ 14) {V U : Submodule F L} (hv : V.FG) (hu : U.FG)
    (h : TailDeg D (sectionDim V U)) (cpl : TailComplexN D 2 V) :
    ∀ᶠ i in atTop, (32768:ℤ) ∣ value 14 (fun m => 2 * sectionDim V U m) i := by
  have hh : Lead 14 (sectionDim V U) 0 := tail_iff.mp (h.mono hD)
  filter_upwards [tail_complex_tauN cpl hv hu hh h] with n hn
  unfold value
  change (32768:ℤ) ∣ tau 14 ((2:ℤ) • (fun i => sectionDim V U (n+i)))
  rw [map_smul,smul_eq_mul]
  exact hn


theorem fiber_transfer (P : ℕ → Seq) (f G : Seq)
    (ha : ∀ m, (16384:ℤ) ∣ tau 13 (P m))
    (hb : ∀ n, (16384:ℤ) ∣ tau 14 (fun m => P m n))
    (base : ∀ n, delta 14 (fun m => P m n) 0 = 2 * f n)
    (fiber : ∀ m, delta 13 (P m) 0 = G m)
    (hg : (32768:ℤ) ∣ tau 14 G) : (16384:ℤ) ∣ tau 13 f := by
  have hx := tau_mod_two 14 (fun m => tau 13 (P m)) ha
  have hy := tau_mod_two 13 (fun n => tau 14 (fun m => P m n)) hb
  have e : delta 14 (fun n => tau 13 (P n)) 0 = 2 * tau 13 f :=
    delta_tau 14 13 P ((2:ℤ) • f) _ base (map_smul (tau 13) (2:ℤ) f)
  rw [e,tau_commute 14 (tau 13) P] at hx
  rw [delta_tau 13 14 (fun n m => P m n) G _ fiber rfl] at hy
  generalize tau 13 (fun n => tau 14 (fun m => P m n)) = u at hx hy
  norm_num at hx hy
  omega

variable {V W : Submodule F L}

set_option maxHeartbeats 1200000 in
theorem double_fiber {U : Submodule F L} (hv : V.FG) (hw : W.FG) (hu : U.FG)
    (x : ComplexData 2 V) (y : ComplexData 1 W)
    (f : Seq)
    (top : ∀ n : ℕ, Lead 14 (sectionDim V (W^n * U)) (2 * f n))
    (low : SurfaceFiber V W U) : ∀ᶠ i in atTop, (16384:ℤ) ∣ value 13 f i := by
  obtain ⟨G,hG,hr⟩ := low
  obtain ⟨A,hA⟩ := shared_support hu hv hw 14 2 x
  obtain ⟨B,hB⟩ := shared_support hu hw hv 13 1 y
  filter_upwards [hG,eventually_ge_atTop A,eventually_ge_atTop B] with N hN ha' hb'
  let P : ℕ → Seq := fun m n => sectionDim W (V^(N+m)*U) (N+n)
  have ha (m : ℕ) := hA (N+m) (by omega) N ha' _ (top (N+m))
  have hb (m : ℕ) := hB (N+m) (by omega) N hb' _ (hr (N+m))
  have rows (m : ℕ) : P m = fun n => sectionDim W (V^(N+m)*U) (N+n) := rfl
  have cols (n : ℕ) : (fun m => P m n) = fun m => sectionDim V (W^(N+n)*U) (N+m) := by
    ext m
    unfold P sectionDim
    rw [mul_left_comm]
  refine fiber_transfer P (fun i => f (N+i)) (fun i => G (N+i)) ?_ ?_ ?_ ?_ hN
  · intro m
    rw [rows]
    have h := (hb m).2
    rw [Nat.cast_one, one_mul] at h
    exact h
  · intro n
    rw [cols]
    have h : (32768 : ℤ) ∣ 2 * value 14 (sectionDim V (W^(N+n)*U)) N := (ha n).2
    change 16384 ∣ value 14 (sectionDim V (W^(N+n)*U)) N
    omega
  · intro n
    rw [cols,delta_shift,Nat.add_zero,(ha n).1]
  · intro m
    rw [rows,delta_shift,Nat.add_zero,(hb m).1]

end Kap15.Hilbert
