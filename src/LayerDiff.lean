import GradedShape

/-! A first difference of the Hilbert function by removing one generator. -/
noncomputable section
namespace Kap15.Hilbert.Graded
open Submodule
open scoped Pointwise

variable {F L M : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup M] [Module F M] [Module L M] [IsScalarTower F L M]
  [FiniteDimensional L M]

def dim (U : Submodule F M) : ℤ := Module.finrank F U

theorem single_action (x : L) (U : Submodule F M) :
    (F ∙ x) • U = U.map ((LinearMap.lsmul L M x).restrictScalars F) := by
  apply le_antisymm
  · apply lift_span
    rintro _ rfl v hv
    exact ⟨v,hv,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact smul_mem_smul (subset_span (Set.mem_singleton x)) hv

theorem dim_single {x : L} (hx : x ≠ 0) (U : Submodule F M) :
    dim ((F ∙ x) • U) = dim U := by
  rw [single_action]
  let f := (LinearMap.lsmul L M x).restrictScalars F
  have hf : Function.Injective f := fun _ _ h => (smul_right_injective M hx) h
  exact congrArg Int.ofNat (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

theorem dim_sum (Q R : Submodule F M) (hQ : Q.FG) (hR : R.FG) :
    dim (Q ⊔ R) + dim (Q ⊓ R) = dim Q + dim R := by
  have := Module.Finite.iff_fg.mpr hQ
  have := Module.Finite.iff_fg.mpr hR
  unfold dim
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq Q R

theorem layers_le {V V' : Submodule F L} (h : V ≤ V') (W : Submodule F L) (U : Submodule F M)
    (i j : ℕ) : layer V W U i j ≤ layer V' W U i j := by
  induction i with
  | zero => simp only [layer, pow_zero, le_refl]
  | succ i ih =>
    rw [layer_succ, layer_succ]
    exact Submodule.smul_mono h ih

theorem act_comm (V W : Submodule F L) (U : Submodule F M) :
    V • W • U = W • V • U := by rw [← mul_action, mul_comm, mul_action]

theorem layer_start (V W : Submodule F L) (U : Submodule F M) (i j : ℕ) :
    layer V W (V • U) i j = layer V W U (i+1) j := by
  rw [layer_succ]
  unfold layer
  rw [act_comm (W^j) V, act_comm (V^i) V]

theorem layer_insert (R V W : Submodule F L) (U : Submodule F M) (i j : ℕ) :
    layer (R ⊔ V) W U (i+1) j =
      layer V W U (i+1) j ⊔ R • layer (R ⊔ V) W U i j := by
  apply le_antisymm
  · induction i with
    | zero =>
      simp only [layer, Nat.zero_add, pow_one, pow_zero, Submodule.one_smul, Submodule.sup_smul]
      exact le_of_eq (sup_comm ..)
    | succ i ih =>
      rw [layer_succ (R ⊔ V) _ _ (i+1), Submodule.sup_smul]
      apply sup_le le_sup_right
      refine (Submodule.smul_mono le_rfl ih).trans ?_
      rw [Submodule.smul_sup]
      apply sup_le
      · rw [← layer_succ]
        exact le_sup_left
      · rw [act_comm V R]
        exact le_trans (Submodule.smul_mono le_rfl (by
          rw [layer_succ (R ⊔ V) W U i j]
          exact Submodule.smul_mono le_sup_right le_rfl)) le_sup_right
  · apply sup_le (layers_le le_sup_right W U _ _)
    rw [layer_succ]
    exact Submodule.smul_mono le_sup_left le_rfl

def overlap (R V W : Submodule F L) (U : Submodule F M) (i j : ℕ) :=
  layer V W U (i+1) j ⊓ R • layer (R ⊔ V) W U i j

theorem stable_overlap (R : Submodule F L) (s t : Set L) (U : Submodule F M) :
    Stable s t (overlap R (span F s) (span F t) U) := by
  let V := span F s
  let W := span F t
  constructor
  · intro i j
    unfold overlap
    apply le_inf
    · rw [layer_succ _ _ _ (i+1)]
      exact Submodule.smul_mono le_rfl inf_le_left
    · rw [layer_succ (R ⊔ span F s) _ _ i j, act_comm R]
      exact Submodule.smul_mono le_sup_right inf_le_right
  · intro i j
    unfold overlap
    apply le_inf
    · rw [layer_next]
      exact Submodule.smul_mono le_rfl inf_le_left
    · rw [layer_next (R ⊔ span F s), act_comm R]
      exact Submodule.smul_mono le_rfl inf_le_right

def table (V W : Submodule F L) (U : Submodule F M) (i j : ℕ) : ℤ :=
  dim (layer V W U i j)

theorem table_diff {x : L} (hx : x ≠ 0) {V W : Submodule F L} {U : Submodule F M}
    (hv : V.FG) (hw : W.FG) (hu : U.FG) (i j : ℕ) :
    diff (fun k => table ((F ∙ x) ⊔ V) W U k j) i =
      table V W (V • U) i j - dim (overlap (F ∙ x) V W U i j) := by
  have hs := fg_span_singleton (R := F) x
  have h := dim_sum _ _ (finite_layer hv hw hu (i+1) j)
    (finite_action hs (finite_layer (hs.sup hv) hw hu i j))
  rw [dim_single hx] at h
  unfold table overlap
  rw [diff_apply, layer_insert, layer_start]
  omega

end Kap15.Hilbert.Graded
end
