import DoubleTau
import TailTau

/-! Obstruction to a two-dimensional totally isotropic subspace of degree two modulo four. -/
namespace Kap15.Hilbert
open Kap15.Hilbert.Graded Filter
open scoped Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {V W : Submodule F L}

theorem shared_support {U : Submodule F L} (hu : U.FG) (hv : V.FG) (hw : W.FG) (d k : ℕ)
    (cpl : ComplexData k V) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ a : ℤ,
      Lead d (sectionDim V (W^n*U)) a →
      delta d (sectionDim V (W^n*U)) m = a ∧
      2^(d+1) ∣ (k:ℤ) * value d (sectionDim V (W^n*U)) m := by
  obtain ⟨r,h⟩ := uniform_exists hv hw hu
  let e := max (d+2) r
  obtain ⟨N,hN⟩ := h.higher (le_max_right (d+2) r)
  refine ⟨N,fun n hn m hm a ha => ?_⟩
  have hp : ∀ i ≥ N, delta e (sectionDim V (W^n*U)) i = 0 := by
    intro i hi
    exact hN i hi n hn
  have h0 := (tail_iff.mp ha.next).at_range (e := e) (le_max_left _ _) hp
  refine ⟨ha.at_range (e := e) (by unfold e; omega) hp m hm, ?_⟩
  exact value_descent (fun i hi => h0 i (hm.trans hi))
    (complex_tau cpl hv ((hw.pow n).mul hu) ha)

theorem plane_obstruction (P : ℕ → Seq)
    (ha : ∀ m, 16384 ∣ tau 13 (P m))
    (hb : ∀ n, 16384 ∣ tau 14 (fun m => P m n))
    (c r : ℤ) (base : ∀ n, delta 14 (fun m => P m n) 0 = 4*c + n*(8*r+4))
    (G : Seq) (hg : (32768:ℤ) ∣ tau 14 G)
    (fiber : ∀ m, delta 13 (P m) 0 = G m) : False := by
  have hx := tau_mod_two 14 (fun m => tau 13 (P m)) ha
  have hy := tau_mod_two 13 (fun n => tau 14 (fun m => P m n)) hb
  have e := delta_tau 14 13 P (fun n => 4*c + n*(8*r+4)) _ base (tau_affine 12 _ _)
  rw [e,tau_commute 14 (tau 13) P] at hx
  rw [delta_tau 13 14 (fun n m => P m n) G _ fiber rfl] at hy
  generalize tau 13 (fun n => tau 14 (fun m => P m n)) = u at hx hy
  norm_num at hx hy
  omega

def SurfaceFiber (V W U : Submodule F L) : Prop :=
  ∃ G : Seq, (∀ᶠ m in atTop, (32768 : ℤ) ∣ value 14 G m) ∧
    ∀ m, Lead 13 (sectionDim W (V^m * U)) (G m)

theorem surface_tau {V U : Submodule F L} (hv : V.FG) (hu : U.FG)
    (h : TailDeg 3 (sectionDim V U)) (cpl : TailComplex 2 V) :
    ∀ᶠ i in atTop, (32768:ℤ) ∣ value 14 (fun m => 2 * sectionDim V U m) i := by
  have hh : Lead 14 (sectionDim V U) 0 := tail_iff.mp (h.mono (by decide))
  filter_upwards [tail_complex_tau cpl hv hu hh h] with n hn
  unfold value
  change (32768:ℤ) ∣ tau 14 ((2:ℤ) • (fun i => sectionDim V U (n+i)))
  rw [map_smul,smul_eq_mul]
  exact hn

set_option maxHeartbeats 1200000 in
theorem double_surface {U : Submodule F L} (hv : V.FG) (hw : W.FG) (hu : U.FG)
    (x : ComplexData 2 V) (y : ComplexData 1 W)
    {D : ℕ} (hD : D % 4 = 2)
    (top : ∀ n : ℕ, Lead 14 (sectionDim V (W^n * U)) (2 * (D:ℤ) * (n+1)))
    (low : SurfaceFiber V W U) : False := by
  obtain ⟨G,hG,hr⟩ := low
  obtain ⟨A,hA⟩ := shared_support hu hv hw 14 2 x
  obtain ⟨B,hB⟩ := shared_support hu hw hv 13 1 y
  obtain ⟨N,hN,ha',hb'⟩ := (hG.and ((eventually_ge_atTop A).and (eventually_ge_atTop B))).exists
  let P : ℕ → Seq := fun m n => sectionDim W (V^(N+m)*U) (N+n)
  have ha (m : ℕ) := hA (N+m) (by omega) N ha' _ (top (N+m))
  have hb (m : ℕ) := hB (N+m) (by omega) N hb' _ (hr (N+m))
  have rows (m : ℕ) : P m = fun n => sectionDim W (V^(N+m)*U) (N+n) := rfl
  have cols (n : ℕ) : (fun m => P m n) = fun m => sectionDim V (W^(N+n)*U) (N+m) := by
    ext m
    unfold P sectionDim
    rw [mul_left_comm]
  let r : ℤ := (D:ℤ) / 4
  have e : (D:ℤ) = 4*r+2 := by unfold r; omega
  refine plane_obstruction P ?_ ?_ ((2*r+1)*(N+1)) r ?_ (fun m => G (N+m)) hN ?_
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
    rw [cols,delta_shift,Nat.add_zero,(ha n).1,e]
    push_cast
    ring
  · intro m
    rw [rows,delta_shift,Nat.add_zero,(hb m).1]

end Kap15.Hilbert
