import ResidueIndex

/-!
# Simultaneous annihilators of an arbitrary totally isotropic family

Intersecting the annihilators one at a time halves the dimension at
each step. Dual vectors for the polar form preserve all earlier kernels.
-/

namespace Kap15.CliffordKernel
open Module CliffordAlgebra QuadraticMap
variable {K V I : Type} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
variable (q : QuadraticForm K V) (t : V) (u : I → V)

theorem dual_family [FiniteDimensional K V] [DecidableEq I]
    (hq : q.Nondegenerate) (li : LinearIndependent K u) :
    ∃ v : I → V, ∀ i j, polar q (u j) (v i) = if j = i then 1 else 0 := by
  obtain ⟨r,hr⟩ := (Finsupp.linearCombination K u).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp li)
  have hr' (j : I) : r (u j) = Finsupp.single j 1 := by
    have h := DFunLike.congr_fun hr (Finsupp.single j 1)
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] using h
  let f (i : I) : Dual K V := (Finsupp.lapply i).comp r
  have hb := nondegenerate_polar_iff.mpr hq
  refine ⟨fun i => (LinearMap.BilinForm.toDual q.polarBilin hb).symm (f i), ?_⟩
  intro i j
  rw [polar_comm]
  change q.polarBilin ((LinearMap.BilinForm.toDual q.polarBilin hb).symm (f i)) (u j) = _
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  change r (u j) i = _
  rw [hr', Finsupp.single_apply]

noncomputable def common (s : Finset I) : Submodule K (even q) where
  carrier := {w | ∀ i ∈ s, w ∈ LinearMap.ker (op q t (u i))}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' ha hb i hi := Submodule.add_mem _ (ha i hi) (hb i hi)
  smul_mem' c _ hw i hi := Submodule.smul_mem _ c (hw i hi)

theorem common_left (ht : q t ≠ 0) (s : Finset I) (c w : even q) (hw : w ∈ common q t u s) :
    c * w ∈ common q t u s := fun i hi => ker_left q t (u i) ht c w (hw i hi)

theorem common_stable (s : Finset I) (v : V) (hv : ∀ i ∈ s, polar q (u i) v = 0)
    (w : even q) (hw : w ∈ common q t u s) : op q t v w ∈ common q t u s :=
  fun i hi => ker_stable q t (u i) v (hv i hi) (hw i hi)

set_option maxHeartbeats 650000 in
theorem common_half [DecidableEq I] [FiniteDimensional K (even q)] (ht : q t ≠ 0)
    (hz : ∀ i, q (u i) = 0) (ho : ∀ i j, polar q (u i) (u j) = 0)
    (s : Finset I) (i : I) (hi : i ∉ s) (v : V)
    (hv : ∀ j, polar q (u j) v = if j = i then 1 else 0) :
    2 * finrank K (common q t u (insert i s)) = finrank K (common q t u s) := by
  let P := common q t u s
  have hv' (j : I) (hj : j ∈ s) : polar q (u j) v = 0 :=
    (hv j).trans (if_neg (show j ≠ i from fun e => hi (e ▸ hj)))
  let f : End K P := (op q t (u i)).restrict
    (common_stable q t u s (u i) (fun j _ => ho j i))
  let g : End K P := (((q t * polar q (u i) v)⁻¹ : K) • op q t v).restrict
    (fun w hw => P.smul_mem _ (common_stable q t u s v hv' w hw))
  have hf (w : P) : f (f w) = 0 := Subtype.ext (op_nil q t (u i) (hz i) w)
  have hg (w : P) : f (g w) + g (f w) = w :=
    Subtype.ext (partner q t (u i) v ht (by rw [hv, if_pos rfl]; exact one_ne_zero) w)
  have eq : common q t u (insert i s) = (LinearMap.ker f).map P.subtype := by
    ext w
    constructor
    · intro hw
      have h : w ∈ P := fun j hj => hw j (Finset.mem_insert_of_mem hj)
      refine ⟨⟨w,h⟩, LinearMap.mem_ker.mpr (Subtype.ext ?_), rfl⟩
      exact LinearMap.mem_ker.mp (hw i (Finset.mem_insert_self _ _))
    · rintro ⟨z,hz',rfl⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hz'))
      · exact z.property j hj
  rw [eq, Submodule.finrank_map_subtype_eq]
  exact ActionRank.half f g hf hg

theorem common_rank [FiniteDimensional K V] [FiniteDimensional K (even q)]
    (hq : q.Nondegenerate) (ht : q t ≠ 0) (li : LinearIndependent K u)
    (hz : ∀ i, q (u i) = 0) (ho : ∀ i j, polar q (u i) (u j) = 0) (s : Finset I) :
    2 ^ s.card * finrank K (common q t u s) = finrank K (even q) := by
  classical
  obtain ⟨v,hv⟩ := dual_family q u hq li
  induction s using Finset.induction_on with
  | empty =>
    have eq : common q t u ∅ = ⊤ :=
      top_unique (fun _ _ i hi => (Finset.notMem_empty i hi).elim)
    rw [eq, Finset.card_empty, pow_zero, one_mul, finrank_top]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc,
      common_half q t u ht hz ho s i hi (v i) (hv i), ih]

end Kap15.CliffordKernel
