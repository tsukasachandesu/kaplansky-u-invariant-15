import GradedTags

/-! Noetherian stabilization of compatible subspaces in two degrees. -/
noncomputable section
namespace Kap15.Hilbert.Graded
open Submodule
open scoped Pointwise
variable {F L M : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
  [FiniteDimensional L M]

variable {s t : Set L} {C : ℕ → ℕ → Submodule F M}

theorem mul_action (V W : Submodule F L) (U : Submodule F M) :
    (V * W) • U = V • W • U := Submodule.smul_assoc V W U

def layer (V W : Submodule F L) (U : Submodule F M) (i j : ℕ) :=
  V^i • W^j • U

theorem layer_succ (V W : Submodule F L) (U : Submodule F M) (i j : ℕ) :
    layer V W U (i+1) j = V • layer V W U i j := by
  simp only [layer, pow_succ', mul_action]

theorem layer_swap (V W : Submodule F L) (U : Submodule F M) (i j : ℕ) :
    layer V W U i j = layer W V U j i := by
  simp only [layer, ← mul_action, mul_comm]

theorem layer_next (V W : Submodule F L) (U : Submodule F M) (i j : ℕ) :
    layer V W U i (j+1) = W • layer V W U i j := by
  rw [layer_swap, layer_succ, layer_swap]

theorem stable_layer (U : Submodule F M) :
    Stable s t (Graded.layer (span F s) (span F t) U) :=
  ⟨fun _ _ => le_of_eq (layer_succ ..).symm, fun _ _ => le_of_eq (layer_next ..).symm⟩

theorem lift_span {S : Set L} {A B : Submodule F M}
    (h : ∀ a ∈ S, ∀ v ∈ A, a • v ∈ B) : span F S • A ≤ B := by
  refine smul_le.mpr fun a ha v hv => ?_
  induction ha using span_induction with
  | mem a ha => exact h a ha v hv
  | zero => rw [zero_smul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_smul]; exact add_mem hx hy
  | smul r a _ ih => rw [smul_assoc]; exact smul_mem _ r ih

def unpack (N : Submodule (↥(Rees F s t)) (Ambient L M)) (i j : ℕ) : Submodule F M :=
  (N.restrictScalars F).comap (tag F L i j)

theorem Stable.unpack (N : Submodule (↥(Rees F s t)) (Ambient L M)) :
    Stable s t (Graded.unpack N) := by
  constructor
  · intro i j
    apply lift_span
    intro a ha v hv
    let b : Rees F s t := ⟨AddMonoidAlgebra.single (1,0) a,
      Algebra.subset_adjoin (Or.inl ⟨a,ha,rfl⟩)⟩
    change tag F L (i+1) j (a • v) ∈ N
    have h : AddMonoidAlgebra.single (1,0) a • tag F L i j v ∈ N :=
      N.smul_mem b (show tag F L i j v ∈ N from hv)
    rwa [move, Nat.add_comm 1, zero_add] at h
  · intro i j
    apply lift_span
    intro a ha v hv
    let b : Rees F s t := ⟨AddMonoidAlgebra.single (0,1) a,
      Algebra.subset_adjoin (Or.inr ⟨a,ha,rfl⟩)⟩
    change tag F L i (j+1) (a • v) ∈ N
    have h : AddMonoidAlgebra.single (0,1) a • tag F L i j v ∈ N :=
      N.smul_mem b (show tag F L i j v ∈ N from hv)
    rwa [move, Nat.add_comm 1, zero_add] at h

theorem Stable.contains (h : Stable s t C) {U : Submodule F M} (hU : U ≤ C 0 0) :
    ∀ i j, layer (span F s) (span F t) U i j ≤ C i j := by
  intro i j
  induction i with
  | zero =>
    induction j with
    | zero => simpa only [layer, pow_zero, Submodule.one_smul] using hU
    | succ j ih =>
      rw [layer_next]
      exact (Submodule.smul_mono le_rfl ih).trans (h.right 0 j)
  | succ i ih =>
    rw [layer_succ]
    exact (Submodule.smul_mono le_rfl ih).trans (h.left i j)

theorem pack_fg (hs : s.Finite) (ht : t.Finite) {U : Submodule F M} (hu : U.FG)
    (hc : ∀ i j, C i j ≤ layer (span F s) (span F t) U i j) : (pack s t C).FG := by
  haveI := noeth F hs ht
  obtain ⟨S, hS, eS⟩ := fg_def.mp hu
  let N := span (↥(Rees F s t)) (tag F L 0 0 '' S)
  have hN : U ≤ unpack N 0 0 := by
    rw [← eS]
    exact span_le.mpr (fun v hv => subset_span ⟨v,hv,rfl⟩)
  apply (fg_span (hS.image (tag F L 0 0)) (R := ↥(Rees F s t))).of_le
  refine span_le.mpr ?_
  rintro _ ⟨i,j,v,hv,rfl⟩
  exact (Stable.unpack N).contains hN i j (hc i j hv)

def limit (s : Set L) (C : ℕ → ℕ → Submodule F M) (n i j : ℕ) :=
  if i ≤ n then C i j else (span F s)^(i-n) • C n j

theorem limit_base (n j : ℕ) : limit s C n n j = C n j := if_pos le_rfl

theorem limit_succ (n i j : ℕ) (hi : n ≤ i) :
    limit s C n (i+1) j = span F s • limit s C n i j := by
  have h : limit s C n i j = (span F s)^(i-n) • C n j := by
    rcases hi.eq_or_lt with rfl | h
    · simp [limit_base, Submodule.one_smul]
    · exact if_neg h.not_ge
  rw [h, limit, if_neg (by omega), show i+1-n = i-n+1 by omega, pow_succ', mul_action]

theorem Stable.limit (h : Stable s t C) (n : ℕ) : Stable s t (Graded.limit s C n) := by
  constructor
  · intro i j
    by_cases hi : n ≤ i
    · rw [limit_succ _ _ _ hi]
    simp only [Graded.limit, if_pos (show i ≤ n by omega), if_pos (show i+1 ≤ n by omega)]
    exact h.left i j
  · intro i j
    by_cases hi : i ≤ n
    · simpa only [Graded.limit, if_pos hi] using h.right i j
    simp only [Graded.limit, if_neg hi, ← mul_action]
    rw [mul_comm, mul_action]
    exact Submodule.smul_mono le_rfl (h.right n j)

def trunc (s t : Set L) (C : ℕ → ℕ → Submodule F M) :
    ℕ →o Submodule (↥(Rees F s t)) (Ambient L M) where
  toFun n := span (↥(Rees F s t))
    {v | ∃ i j, i ≤ n ∧ ∃ u ∈ C i j, tag F L i j u = v}
  monotone' i j h := by
    refine span_mono ?_
    rintro _ ⟨k,l,hk,v,hv,rfl⟩
    exact ⟨k,l,hk.trans h,v,hv,rfl⟩

theorem Stable.stabilize (h : Stable s t C) (hg : (pack s t C).FG) :
    ∃ n, ∀ i ≥ n, ∀ j, C (i+1) j = span F s • C i j := by
  have hsup : iSup (trunc s t C) = pack s t C := by
    apply le_antisymm
    · refine iSup_le fun i => span_mono ?_
      rintro _ ⟨k,l,_,v,hv,rfl⟩
      exact ⟨k,l,v,hv,rfl⟩
    · refine span_le.mpr ?_
      rintro _ ⟨k,l,v,hv,rfl⟩
      exact mem_iSup_of_mem k (subset_span ⟨k,l,le_rfl,v,hv,rfl⟩)
  obtain ⟨n, hn⟩ := hg.stabilizes_of_iSup_eq (trunc s t C) hsup
  refine ⟨n, fun i hi j => le_antisymm ?_ (h.left i j)⟩
  have hsub : pack s t C ≤ pack s t (Graded.limit s C n) := by
    rw [hn]
    refine span_mono ?_
    rintro _ ⟨k,l,hk,v,hv,rfl⟩
    exact ⟨k,l,v,by simpa only [Graded.limit, if_pos hk] using hv,rfl⟩
  have hle : ∀ k, n ≤ k → Graded.limit s C n k j ≤ C k j := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [limit_base]
    | succ l hl ih =>
      rw [limit_succ _ _ _ hl]
      exact (Submodule.smul_mono le_rfl ih).trans (h.left l j)
  intro v hv
  have hv' := (h.limit n).reflect (hsub (tag_mem hv))
  rw [limit_succ _ _ _ hi] at hv'
  exact Submodule.smul_mono le_rfl (hle i hi) hv'

end Kap15.Hilbert.Graded
end
