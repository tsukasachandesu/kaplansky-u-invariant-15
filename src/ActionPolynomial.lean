import ComplexTau

/-! Multiplication of a fixed finite space does not raise the degree. -/
namespace Kap15.Hilbert.Graded
open Submodule Filter
open scoped Pointwise
variable {F L M : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
    [FiniteDimensional L M] {V : Submodule F L} {U : Submodule F M} {d : ℕ}

theorem action_single_le (hV : V.FG) (y : M) : dim (V • (F ∙ y)) ≤ dim V := by
  let f := (LinearMap.toSpanSingleton L M y).restrictScalars F
  have h : V • (F ∙ y) ≤ V.map f := by
    refine Submodule.smul_le.mpr ?_
    intro a ha x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨c • a, V.smul_mem c ha,?_⟩
    rw [map_smul,smul_comm a c]
    rfl
  have := Module.Finite.iff_fg.mpr hV
  have := Module.Finite.iff_fg.mpr (hV.map f)
  exact Int.ofNat_le.mpr ((Submodule.finrank_mono h).trans (Submodule.finrank_map_le f V))

theorem action_bound (hU : U.FG) :
    ∃ c : ℤ, ∀ V : Submodule F L, V.FG → dim (V • U) ≤ c * dim V := by
  classical
  obtain ⟨s,rfl⟩ := hU
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,fun V hV => ?_⟩
    rw [Finset.coe_empty,span_empty,Submodule.smul_bot,dim,finrank_bot,zero_mul]
    simp
  | @insert y s _ ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨1+c,fun V hV => ?_⟩
    rw [Finset.coe_insert,span_insert,Submodule.smul_sup,add_mul,one_mul]
    have h := dim_sum (V • (F ∙ y)) (V • span F (s : Set M))
      (finite_action hV (fg_span_singleton y)) (finite_action hV (fg_span s.finite_toSet))
    exact (le_trans (le_add_of_nonneg_right (Int.natCast_nonneg _)) h.le).trans
      (add_le_add (action_single_le hV y) (hc V hV))

theorem action_degree (hv : V.FG) (hd : TailDeg d (growth V)) (hu : U.FG) :
    TailDeg d (fun i => dim (V^i • U)) := by
  obtain ⟨c,hc⟩ := action_bound (L := L) hu
  have hh := (tail_iff.mp hd).scale c
  rw [mul_zero] at hh
  exact tail_iff.mpr (Lead.of_zero_bound (power_degrees hv hu) _ hh
    (fun i => Int.natCast_nonneg _) (Eventually.of_forall fun i => hc _ (hv.pow i)))

#print axioms action_degree
end Kap15.Hilbert.Graded
