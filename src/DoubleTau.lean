import SectionLead

/-! The two-direction obstruction for products of spaces in the function field. -/
namespace Kap15.Hilbert
open Kap15.Hilbert.Graded Filter
open scoped Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {V W : Submodule F L}

theorem Uniform.higher {P : ℕ → Seq} {d e : ℕ} (h : Uniform d P) (he : d ≤ e) :
    Uniform e P := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ e he ih => exact ih.next

theorem shared_range (hv : V.FG) (hw : W.FG) (d k : ℕ)
    (cpl : ComplexData k V) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ a : ℤ,
      Lead d (sectionDim V (W^n)) a →
      delta d (sectionDim V (W^n)) m = a ∧
      2^(d+1) ∣ (k:ℤ) * value d (sectionDim V (W^n)) m := by
  obtain ⟨r,h⟩ := uniform_exists hv hw (finite_one (F := F) (A := L))
  let e := max (d+2) r
  obtain ⟨N,hN⟩ := h.higher (le_max_right (d+2) r)
  refine ⟨N,fun n hn m hm a ha => ?_⟩
  have hp : ∀ i ≥ N, delta e (sectionDim V (W^n)) i = 0 := by
    intro i hi
    have he : (fun j => table V W (1 : Submodule F L) j n) = sectionDim V (W^n) := by
      ext j
      change dim (V^j * (W^n * 1)) = dim (V^j * W^n)
      rw [mul_one]
    have h' := hN i hi n hn
    rw [he] at h'
    exact h'
  have h0 := (tail_iff.mp ha.next).at_range (e := e) (le_max_left _ _) hp
  refine ⟨ha.at_range (e := e) (by unfold e; omega) hp m hm, ?_⟩
  exact value_descent (fun i hi => h0 i (hm.trans hi))
    (complex_tau cpl hv (hw.pow n) ha)

def LowFiber (V W : Submodule F L) : Prop :=
  ∃ (c r : ℤ) (N : ℕ), ∀ m ≥ N, Lead 13 (sectionDim W (V^m)) (2*c + m*(4*r))

set_option maxHeartbeats 1200000 in
theorem double_tau (hv : V.FG) (hw : W.FG)
    (x : ComplexData 2 V) (y : ComplexData 1 W)
    (top : ∀ n : ℕ, Lead 14 (sectionDim V (W^n)) 2)
    (low : LowFiber V W) : False := by
  obtain ⟨c,r,R,hr⟩ := low
  obtain ⟨A,hA⟩ := shared_range hv hw 14 2 x
  obtain ⟨B,hB⟩ := shared_range hw hv 13 1 y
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
    change 2^(13+1) ∣ (↑(1:ℕ) : ℤ) * value 13 (sectionDim W (V^(N+m))) N at h
    rw [Nat.cast_one, one_mul] at h
    exact h
  · intro n
    rw [cols]
    have h : (32768 : ℤ) ∣ 2 * value 14 (sectionDim V (W^(N+n))) N := (ha n).2
    change 16384 ∣ value 14 (sectionDim V (W^(N+n))) N
    omega
  · intro n
    rw [cols,delta_shift,Nat.add_zero]
    exact (ha n).1

end Kap15.Hilbert
