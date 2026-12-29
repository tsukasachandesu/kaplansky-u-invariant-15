import LayerDiff

/-! Eventual vanishing of finite differences, uniformly in both degrees. -/
noncomputable section
namespace Kap15.Hilbert

theorem delta_shift (d : ℕ) (f : Seq) (b i : ℕ) :
    delta d (fun k => f (b+k)) i = delta d f (b+i) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [delta_succ, delta_succ, show diff (fun k => f (b+k)) =
      (fun k => diff f (b+k)) by ext k; simp only [diff_apply, Nat.add_assoc]]
    exact ih (diff f)

theorem delta_tail {d n : ℕ} {f g : Seq} (h : ∀ k ≥ n, f k = g k) :
    delta d f n = delta d g n := by
  have e : (fun k => f (n+k)) = fun k => g (n+k) := funext fun k => h _ (by omega)
  simpa only [delta_shift, Nat.add_zero] using congrArg (fun f => delta d f 0) e

def TailDeg (d : ℕ) (f : Seq) := ∃ N, ∀ i ≥ N, delta d f i = 0

def Uniform (d : ℕ) (P : ℕ → Seq) := ∃ N, ∀ i ≥ N, ∀ j ≥ N, delta d (fun k => P k j) i = 0

theorem Uniform.shift {P : ℕ → Seq} {d : ℕ} {n : ℕ}
    (h : Uniform d (fun i j => P (n+i) (n+j))) : Uniform d P := by
  obtain ⟨N, hN⟩ := h
  refine ⟨n+N, ?_⟩
  intro i hi j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ j by omega)
  rw [← delta_shift]
  exact hN i (by omega) j (by omega)

theorem Uniform.next {P : ℕ → Seq} {d : ℕ} (h : Uniform d P) : Uniform (d+1) P := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [← diff_delta, diff_apply, hN _ (by omega) j hj, hN _ hi j hj, sub_zero]

theorem Uniform.sub_step {P M N : ℕ → Seq} {d : ℕ} (hm : Uniform d M) (hn : Uniform d N)
    (he : ∀ i j, diff (fun k => P k j) i = M i j - N i j) : Uniform (d+1) P := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨n, hn⟩ := hn
  refine ⟨max m n, fun i hi j hj => ?_⟩
  rw [delta_succ, show diff (fun k => P k j) =
    (fun k => M k j) - (fun k => N k j) from funext (fun k => he k j),
    map_sub, Pi.sub_apply, hm i (by omega) j (by omega), hn i (by omega) j (by omega), sub_zero]

namespace Graded
open Submodule
open scoped Pointwise

variable {F L M : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
  [FiniteDimensional L M]

theorem uniform_table (s t : Finset L) {U : Submodule F M} (hu : U.FG) :
    Uniform s.card (table (span F (s : Set L)) (span F (t : Set L)) U) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    refine ⟨1, fun i hi j _ => ?_⟩
    rw [Finset.card_empty, delta_zero, Finset.coe_empty, Submodule.span_empty]
    unfold table dim layer
    rw [Submodule.bot_pow (by omega : i ≠ 0), Submodule.bot_smul, finrank_bot]
    rfl
  | @insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx, Finset.coe_insert, span_insert]
    by_cases hz : x = 0
    · subst x
      rw [span_singleton_eq_bot.mpr rfl, bot_sup_eq]
      exact (ih hu).next
    let V := span F (s : Set L)
    let W := span F (t : Set L)
    have hV : V.FG := fg_span s.finite_toSet
    have hW : W.FG := fg_span t.finite_toSet
    let R := F ∙ x
    let C := overlap R V W U
    have hc : ∀ i j, C i j ≤ layer V W (V • U) i j := by
      intro i j
      rw [layer_start]
      exact inf_le_left
    obtain ⟨n,A,hA,hrect⟩ := (stable_overlap R (s : Set L) (t : Set L) U).rectangle
      s.finite_toSet t.finite_toSet (finite_action hV hu) hc
    have hI : Uniform s.card (fun i j => dim (C i j)) := by
      apply Uniform.shift (n := n)
      change Uniform s.card (fun i j => dim (overlap R V W U (n+i) (n+j)))
      have he : ∀ i j, C (n+i) (n+j) = layer V W A i j := hrect
      change Uniform s.card (fun i j => dim (C (n+i) (n+j)))
      simp_rw [he]
      exact ih hA
    exact (ih (finite_action hV hu)).sub_step hI (table_diff hz hV hW hu)

theorem uniform_exists {V W : Submodule F L} {U : Submodule F M}
    (hv : V.FG) (hw : W.FG) (hu : U.FG) : ∃ d, Uniform d (table V W U) := by
  obtain ⟨s, rfl⟩ := hv
  obtain ⟨t, rfl⟩ := hw
  exact ⟨s.card, uniform_table s t hu⟩

theorem power_degrees {V : Submodule F L} {U : Submodule F M}
    (hv : V.FG) (hu : U.FG) : ∃ d, TailDeg d (fun k => dim (V^k • U)) := by
  obtain ⟨d, n, h⟩ := uniform_exists hv (show (1 : Submodule F L).FG from
    by simpa using (hv.pow 0)) hu
  refine ⟨d, n, fun i hi => ?_⟩
  simpa only [table, layer, one_pow, Submodule.one_smul] using h i hi n le_rfl

end Graded
end Kap15.Hilbert
end
