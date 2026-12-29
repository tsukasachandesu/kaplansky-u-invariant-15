import TauDescent
import ImageGrowth
import ComplexData

/-! A Clifford action forces the Hilbert congruence in all sufficiently high degrees. -/
namespace Kap15.Hilbert
open Kap15.Hilbert.Graded Filter
open scoped Pointwise

variable {F L : Type} [Field F] [Field L] [Algebra F L]

noncomputable def sectionDim (V U : Submodule F L) : Seq := fun i => dim (V^i * U)

theorem section_poly {V U : Submodule F L} (hv : V.FG) (hu : U.FG) :
    PolyTail (sectionDim V U) := Graded.power_degrees hv hu

theorem map_action {M : Type} [AddCommGroup M] [Module F M] [Module L M]
    [IsScalarTower F L M] (f : M →ₗ[L] M) (Y : Submodule F M) (W : Submodule F L) :
    (W • Y).map (f.restrictScalars F) = W • Y.map (f.restrictScalars F) := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    change f v ∈ _
    refine Submodule.smul_induction_on hv ?_ ?_
    · intro a ha x hx
      rw [map_smul]
      exact Submodule.smul_mem_smul ha ⟨x,hx,rfl⟩
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
  · refine Submodule.smul_le.mpr ?_
    rintro a ha _ ⟨v,hv,rfl⟩
    exact ⟨a • v,Submodule.smul_mem_smul ha hv,map_smul f a v⟩

set_option maxHeartbeats 900000 in
theorem complex_tau {V U : Submodule F L} {k d : ℕ} {a : ℤ}
    (data : ComplexData k V) (hv : V.FG) (hu : U.FG)
    (h : Lead d (sectionDim V U) a) :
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
  apply exact_range h hr
  · exact fun i => Int.natCast_nonneg _
  · intro i
    rw [← hd i]
    letI := Module.Finite.iff_fg.mpr (fg _ (hb i))
    unfold r dim
    exact_mod_cast Submodule.finrank_map_le f (T (B i))
  · intro i
    unfold r dim
    exact_mod_cast div _ (hb i)
  · obtain ⟨n,hn⟩ := shift_kernel V hv (fg U hu) D
    refine eventually_atTop.mpr ⟨n, ?_⟩
    intro i hi
    have key : T (B (i+1)) ⊓ LinearMap.ker f = (T (B i)).map f := by
      refine le_antisymm ?_ (by rw [hsucc]; exact sub _)
      rw [hT (i+1), hn i hi, ← hT i]
      exact sup _
    rw [← hd (i+1), ← rank_nullity f (T (B (i+1))) (fg _ (hb (i+1))), key, add_comm]

end Kap15.Hilbert
