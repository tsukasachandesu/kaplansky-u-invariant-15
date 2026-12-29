import GrowthThree

/-! Commuting the Hilbert evaluations for the fourteen-form and the thirteen-form. -/
namespace Kap15.Hilbert.Thirteen
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F L : Type} [Field F] [Field L] [Algebra F L]

def SurfaceFiber (V W U : Submodule F L) : Prop :=
  ∃ G : Seq, (∀ᶠ m in atTop, (8192 : ℤ) ∣ value 12 G m) ∧
    ∀ m, Lead 11 (sectionDim W (V^m * U)) (G m)

theorem fiber_congruence {D : ℕ} (hD : D ≤ 12) {V U : Submodule F L} (hv : V.FG) (hu : U.FG)
    (h : TailDeg D (sectionDim V U)) (cpl : TailComplexN D 2 V) :
    ∀ᶠ i in atTop, (8192:ℤ) ∣ value 12 (fun m => 2 * sectionDim V U m) i := by
  have hh : Lead 12 (sectionDim V U) 0 := tail_iff.mp (h.mono hD)
  filter_upwards [tail_complex_tauN cpl hv hu hh h] with n hn
  unfold value
  change (8192:ℤ) ∣ tau 12 ((2:ℤ) • (fun i => sectionDim V U (n+i)))
  rw [map_smul,smul_eq_mul]
  exact hn


theorem fiber_transfer (P : ℕ → Seq) (f G : Seq)
    (ha : ∀ m, (4096:ℤ) ∣ tau 11 (P m))
    (hb : ∀ n, (4096:ℤ) ∣ tau 12 (fun m => P m n))
    (base : ∀ n, delta 12 (fun m => P m n) 0 = 2 * f n)
    (fiber : ∀ m, delta 11 (P m) 0 = G m)
    (hg : (8192:ℤ) ∣ tau 12 G) : (4096:ℤ) ∣ tau 11 f := by
  have hx := tau_mod_two 12 (fun m => tau 11 (P m)) ha
  have hy := tau_mod_two 11 (fun n => tau 12 (fun m => P m n)) hb
  have e : delta 12 (fun n => tau 11 (P n)) 0 = 2 * tau 11 f :=
    delta_tau 12 11 P ((2:ℤ) • f) _ base (map_smul (tau 11) (2:ℤ) f)
  rw [e,tau_commute 12 (tau 11) P] at hx
  rw [delta_tau 11 12 (fun n m => P m n) G _ fiber rfl] at hy
  generalize tau 11 (fun n => tau 12 (fun m => P m n)) = u at hx hy
  norm_num at hx hy
  omega

variable {V W : Submodule F L}

set_option maxHeartbeats 1200000 in
theorem double_fiber {U : Submodule F L} (hv : V.FG) (hw : W.FG) (hu : U.FG)
    (x : ComplexData 2 V) (y : ComplexData 1 W)
    (f : Seq)
    (top : ∀ n : ℕ, Lead 12 (sectionDim V (W^n * U)) (2 * f n))
    (low : SurfaceFiber V W U) : ∀ᶠ i in atTop, (4096:ℤ) ∣ value 11 f i := by
  obtain ⟨G,hG,hr⟩ := low
  obtain ⟨A,hA⟩ := shared_support hu hv hw 12 2 x
  obtain ⟨B,hB⟩ := shared_support hu hw hv 11 1 y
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
    have h : (8192 : ℤ) ∣ 2 * value 12 (sectionDim V (W^(N+n)*U)) N := (ha n).2
    change 4096 ∣ value 12 (sectionDim V (W^(N+n)*U)) N
    omega
  · intro n
    rw [cols,delta_shift,Nat.add_zero,(ha n).1]
  · intro m
    rw [rows,delta_shift,Nat.add_zero,(hb m).1]

end Kap15.Hilbert.Thirteen
