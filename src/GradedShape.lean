import GradedStable
import HilbertTau

/-! A uniform rectangular range for the dimensions of a bifiltration. -/

noncomputable section
namespace Kap15.Hilbert.Graded
open Submodule
open scoped Pointwise
variable {F L M : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]

variable [FiniteDimensional L M]

theorem finite_action {V : Submodule F L} {U : Submodule F M} (hv : V.FG) (hu : U.FG) :
    (V • U).FG := by
  obtain ⟨s,hs,rfl⟩ := fg_def.mp hv
  obtain ⟨t,ht,rfl⟩ := fg_def.mp hu
  apply (fg_span (R := F) (hs.smul ht)).of_le
  apply lift_span
  intro a ha v hv
  induction hv using span_induction with
  | mem v hv => exact subset_span ⟨a, ha, v, hv, rfl⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [smul_add]; exact add_mem hv hw
  | smul r x _ ih => rw [smul_comm]; exact smul_mem _ r ih

theorem finite_layer {V W : Submodule F L} {U : Submodule F M}
    (hv : V.FG) (hw : W.FG) (hu : U.FG) (i j : ℕ) : (layer V W U i j).FG :=
  finite_action (hv.pow i) (finite_action (hw.pow j) hu)

variable {s t : Set L} {C : ℕ → ℕ → Submodule F M}

theorem Stable.shift (h : Stable s t C) (hs : s.Finite) (ht : t.Finite)
    {U : Submodule F M} (hu : U.FG)
    (hc : ∀ i j, C i j ≤ layer (span F s) (span F t) U i j) :
    ∃ n, ∀ i ≥ n, ∀ j, C (i+1) j = span F s • C i j :=
  h.stabilize (pack_fg hs ht hu hc)

theorem Stable.swap (h : Stable s t C) : Stable t s (fun j i => C i j) :=
  ⟨fun j i => h.right i j, fun j i => h.left i j⟩

theorem Stable.rectangle (h : Stable s t C) (hs : s.Finite) (ht : t.Finite)
    {U : Submodule F M} (hu : U.FG)
    (hc : ∀ i j, C i j ≤ layer (span F s) (span F t) U i j) :
    ∃ (n : ℕ) (A : Submodule F M), A.FG ∧
      ∀ i j, C (n+i) (n+j) = layer (span F s) (span F t) A i j := by
  obtain ⟨l, hl⟩ := h.shift hs ht hu hc
  obtain ⟨r, hr⟩ := h.swap.shift ht hs hu (fun j i => (hc i j).trans_eq (layer_swap ..))
  let n := max l r
  refine ⟨n, C n n, (finite_layer (fg_span hs) (fg_span ht) hu n n).of_le (hc n n), ?_⟩
  intro i j
  induction i with
  | zero =>
    induction j with
    | zero => simp [layer, Submodule.one_smul]
    | succ j ih =>
      rw [← Nat.add_assoc, hr (n+j) (by unfold n; omega), ih, layer_next]
  | succ i ih =>
    rw [← Nat.add_assoc, hl (n+i) (by unfold n; omega), ih, layer_succ]

theorem shift_kernel (V : Submodule F L) {U : Submodule F M} (hv : V.FG) (hu : U.FG)
    (g : M →ₗ[L] M) :
    ∃ n, ∀ i ≥ n, (V^(i+1) • U) ⊓ (LinearMap.ker (g.restrictScalars F)) =
      V • ((V^i • U) ⊓ LinearMap.ker (g.restrictScalars F)) := by
  obtain ⟨s, hs, rfl⟩ := fg_def.mp hv
  let W := span F (∅ : Set L)
  let C := fun i j => layer (span F s) W U i j ⊓ LinearMap.ker (g.restrictScalars F)
  have stable : Stable s ∅ C := by
    have hk : ∀ (X : Submodule F L) (P : Submodule F M),
        P ≤ LinearMap.ker (g.restrictScalars F) → X • P ≤ LinearMap.ker (g.restrictScalars F) := by
      intro X P hp
      refine smul_le.mpr fun x _ v hv => ?_
      change g (x • v) = 0
      rw [map_smul, show g v = 0 from hp hv, smul_zero]
    constructor
    · intro i j
      exact le_inf ((Submodule.smul_mono le_rfl inf_le_left).trans
        ((stable_layer (s := s) (t := ∅) U).left i j)) (hk _ _ inf_le_right)
    · intro i j
      exact le_inf ((Submodule.smul_mono le_rfl inf_le_left).trans
        ((stable_layer (s := s) (t := ∅) U).right i j)) (hk _ _ inf_le_right)
  obtain ⟨n,hn⟩ := stable.shift hs Set.finite_empty hu (fun _ _ => inf_le_left)
  exact ⟨n, fun i hi => by
    simpa only [C, layer, pow_zero, Submodule.one_smul] using hn i hi 0⟩

end Kap15.Hilbert.Graded
end
