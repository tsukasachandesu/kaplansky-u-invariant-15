import BalancedComplex
import TailComplexN

/-! Folding the two maps for an arbitrary degree cutoff. -/

namespace Kap15.Hilbert
open Module Index Filter
open scoped Pointwise TensorProduct

section Fold

variable {F L M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]

set_option maxHeartbeats 750000 in
theorem fold_tailN {D : ℕ} [FiniteDimensional L M]
    {V : Submodule F L} (T : Submodule F L → Submodule F M) (p q : End L M)
    (fg : ∀ U, U.FG → (T U).FG)
    (rank : ∀ U, U.FG → finrank F (T U) = 16384 * finrank F U)
    (action : ∀ U, T (V * U) = V • T U)
    (div : ∀ U, U.FG → TailDeg D (sectionDim V U) →
      ∀ᶠ m in atTop, 16384 ∣ finrank F ((T (V^m*U)).map (p.restrictScalars F)) +
        finrank F ((T (V^m*U)).map (q.restrictScalars F)))
    (subp : ∀ U, (T U).map (p.restrictScalars F) ≤ T (V*U) ⊓ LinearMap.ker (q.restrictScalars F))
    (subq : ∀ U, (T U).map (q.restrictScalars F) ≤ T (V*U) ⊓ LinearMap.ker (p.restrictScalars F))
    (supp : ∀ U, V • (T U ⊓ LinearMap.ker (q.restrictScalars F)) ≤ (T U).map (p.restrictScalars F))
    (supq : ∀ U, V • (T U ⊓ LinearMap.ker (p.restrictScalars F)) ≤ (T U).map (q.restrictScalars F))
    (hv : V.FG) : Nonempty (TailComplexN D 2 V) := by
  refine ⟨{ M := M × M
            T := fun U => (T U).prod (T U)
            d := offDiag p q
            fg := fun U hu => (fg U hu).prod (fg U hu)
            rank := ?_
            action := ?_
            div := ?_
            sub := ?_
            sup := ?_ }⟩
  · intro U hu
    rw [sq_dim (T U) (fg U hu),rank U hu]
    ring
  · intro U
    rw [action U,sq_action]
  · intro U hu hdeg
    filter_upwards [div U hu hdeg] with m hm
    have hfg := fg (V^m*U) ((hv.pow m).mul hu)
    rw [offDiag_image,pair_dim _ _ (hfg.map _) (hfg.map _)]
    exact hm
  · intro U
    rw [offDiag_image,offDiag_kernel,Submodule.prod_inf_prod]
    exact Submodule.prod_mono (subp U) (subq U)
  · intro U
    rw [offDiag_image,offDiag_kernel,Submodule.prod_inf_prod]
    apply Submodule.smul_le.mpr
    intro r hr z hz
    exact ⟨supp U (Submodule.smul_mem_smul hr hz.1),supq U (Submodule.smul_mem_smul hr hz.2)⟩

end Fold

variable {F L A : Type} [Field F] [Field L] [Algebra F L] [Ring A] [Algebra F A]
    {b : Fin 16 → F}

set_option maxHeartbeats 900000 in
theorem balanced_complexN {D : ℕ} [NeZero (2 : F)] [Nontrivial A]
    (hb : ∀ i, b i ≠ 0) (hi : IndexBound F 6 A) (hr : finrank F A = 16384)
    (hf : Frame (A := A) (Drop.weights b)) (x : Fin 16 → L)
    (hx : (∑ i, algebraMap F L (b i) * x i ^ 2) = 0) (hbal : BalancedN D F L b x) :
    Nonempty (TailComplexN D 2 (Submodule.span F (Set.range x))) := by
  have : FiniteDimensional F A := Module.finite_of_finrank_pos (by rw [hr]; decide)
  obtain ⟨c,hc,P,Q,hP,hQ,hP',hQ'⟩ := gamma_pair hb hf
  let p i := LinearMap.mulRight F (Q i)
  let q i := LinearMap.mulRight F (P i)
  let V := Submodule.span F (Set.range x)
  have hv : V.FG := Submodule.fg_span (Set.finite_range x)
  have hp (i) : p i * q i = algebraMap F (End F A) (c*b i) := right_scalar (hP i)
  have hq (i) : q i * p i = algebraMap F (End F A) (c*b i) := right_scalar (hQ i)
  have hp' (i j) (hne : i ≠ j) : p i*q j + p j*q i = 0 := right_pair_anti (F := F) (hP' i j hne)
  have hq' (i j) (hne : i ≠ j) : q i*p j + q j*p i = 0 := right_pair_anti (F := F) (hQ' i j hne)
  refine fold_tailN (D := D) (layer A) (differential p x) (differential q x)
    (layer_fg A) (fun U hu => (layer_dim A U hu).trans (by rw [hr])) (layer_action A _)
    ?_ (paired_diff_image hq hq' x hx) (paired_diff_image hp hp' x hx)
    (paired_diff_kernel hc hb hp hp' x) (paired_diff_kernel hc hb hq hq' x) hv
  intro U hu hdeg
  filter_upwards [hbal A c hc p q hp hq hp' hq' U hu hdeg] with m hm
  have hd := differential_index_six (p := p) hi hr (Algebra.lsmul F F A)
    (fun r i => right_central (F := F) r (Q i)) x (V^m*U) ((hv.pow m).mul hu)
  rw [← hm,← two_mul,show (16384 : ℕ) = 2*8192 from rfl]
  exact Nat.mul_dvd_mul_left 2 hd

end Kap15.Hilbert
