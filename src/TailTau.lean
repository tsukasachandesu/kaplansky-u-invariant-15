import TailComplex

/-! A congruence when divisibility of the differential ranks holds eventually. -/
namespace Kap15.Hilbert
open Kap15.Hilbert.Graded Filter
open scoped Pointwise

variable {d N : ℕ} {f r : Seq} {k : ℤ}

theorem tail_exact_range (h : Lead d f k) (hr : PolyTail r) (m : ℤ)
    (hn : ∀ i, 0 ≤ r i) (hb : ∀ i, r i ≤ 16384*m*f i)
    (hdiv : ∀ᶠ i in atTop, 16384 ∣ r i)
    (he : ∀ᶠ i in atTop, 16384*m*f (i+1) = r i + r (i+1)) :
    ∀ᶠ i in atTop, 2^(d+1) ∣ m * value d f i := by
  have hz := Lead.of_zero_bound hr _ (tail_iff.mp (h.scale (16384*m)).next)
    hn (Eventually.of_forall hb)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (he.and hdiv)
  obtain ⟨l,hl⟩ := eventually_atTop.mp hz
  refine eventually_atTop.mpr ⟨max n l + 1, ?_⟩
  rintro (_ | i) hi
  · omega
  have hv : delta (d+1) (fun j => r (i+j)) 0 = 0 := by
    simpa only [delta_shift, Nat.add_zero] using hl i (by omega)
  have hi' : ∀ j, 16384*m*f (i+1+j) = r (i+j) + r (i+(j+1)) := by
    intro j
    rw [show i+1+j=i+j+1 by omega]
    exact (hn (i+j) (by omega)).1
  have hh := tau_of_exact d (16384*m) (fun j => f (i+1+j)) (fun j => r (i+j)) hi' hv
  obtain ⟨w,hw⟩ := (hn i (by omega)).2
  simp only [Nat.add_zero, hw] at hh
  unfold value
  refine ⟨w, ?_⟩
  apply mul_left_cancel₀ (show (16384:ℤ) ≠ 0 by decide)
  rw [← mul_assoc, hh]
  ring

variable {F L : Type} [Field F] [Field L] [Algebra F L]

set_option maxHeartbeats 900000 in
theorem tail_complex_tau {V U : Submodule F L} {k d : ℕ} {a : ℤ}
    (data : TailComplex k V) (hv : V.FG) (hu : U.FG)
    (h : Lead d (sectionDim V U) a) (hdeg : TailDeg 3 (sectionDim V U)) :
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

end Kap15.Hilbert
