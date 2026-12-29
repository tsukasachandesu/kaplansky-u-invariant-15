import H4SeedHexagon
import H4SeedGraphAtlas
import H4SeedTransport
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# 一般対称行列が消えるグラフの幾何点

T⁻¹ で戻した枠の可逆小行列を選ぶ。どの小行列が可逆かを仮定しない。
-/
noncomputable section
open Matrix Module Kap15
namespace H4.Generic.IncidenceChart
open H4.Generic.Cycles.Diagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {K : Type} [Field K]

/-- 標準開被覆の添字は選んだ 6 行を前へ移す置換。 -/
theorem pivot_graph (A : Matrix V U K) (h : A.rank = 6) :
    ∃ (e : E ≃ V) (X : Matrix W U K) (r : Matrix U U K),
      IsUnit r.det ∧ (graph X).submatrix e.symm id = A * r := by
  classical
  have dim : finrank K (Submodule.span K (Set.range A.row)) = 6 := by
    rw [← A.rank_eq_finrank_span_row,h]
  have ex := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  rw [dim] at ex
  obtain ⟨v,hv,-,hl⟩ := ex
  choose p hp using hv
  have hi : Function.Injective p := by
    intro i j he
    exact hl.injective (by rw [← hp i,← hp j,he])
  let top := Equiv.ofInjective p hi
  have cnt : Fintype.card W = Fintype.card ↥((Set.range p)ᶜ : Set V) := by
    rw [Fintype.card_compl_set,← Fintype.card_congr top]
    decide
  let e : E ≃ V := (Equiv.sumCongr top (Fintype.equivOfCardEq cnt)).trans
    (Equiv.sumCompl (· ∈ Set.range p))
  let B := A.submatrix p id
  have hb : IsUnit B.det := by
    rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit]
    have eq : B.row = v := funext hp
    rwa [eq]
  let X := (A * B⁻¹).submatrix (fun j : W => e (.inr j)) id
  refine ⟨e, X, B⁻¹, B.isUnit_nonsing_inv_det hb, ?_⟩
  have top_eq : (A * B⁻¹).submatrix p id = 1 := by
    rw [Matrix.submatrix_mul _ _ p id id Function.bijective_id,Matrix.submatrix_id_id]
    exact Matrix.mul_nonsing_inv B hb
  ext i j
  obtain ⟨k,rfl⟩ := e.surjective i
  rw [Matrix.submatrix_apply, e.symm_apply_apply]
  cases k with
  | inl k =>
    change (1 : Matrix U U K) k j = (A * B⁻¹) (p k) j
    exact (congrArg (fun M => M k j) top_eq).symm
  | inr k => rfl

theorem geometric_graph [IsAlgClosed K] (f : Symmetric.F →+* K) :
    ∃ (e : E ≃ V) (X : Matrix W U K),
      let b := Symmetric.T.map f * (graph X).submatrix e.symm id
      bᵀ * diagonal (f.comp Symmetric.embed ∘ coeff₀) * b = 0 := by
  let d := f.comp Symmetric.embed ∘ coeff₀
  have hd : ∀ i, d i ≠ 0 := fun i =>
    (map_ne_zero_iff _ (f.comp Symmetric.embed).injective).mpr (coeff₀_ne i)
  obtain ⟨b,hb,hz⟩ := Hexagon.diagonal_frame d hd
  let t := Symmetric.T.map f
  have ht : IsUnit t.det := by
    change IsUnit (f.mapMatrix Symmetric.T).det
    rw [← f.map_det]
    exact Symmetric.upper.unit.map f
  have rk : (t⁻¹ * b).rank = 6 := by
    rw [rank_mul_eq_right_of_isUnit_det _ _ (t.isUnit_nonsing_inv_det ht),hb]
  obtain ⟨e,X,r,-,he⟩ := pivot_graph _ rk
  refine ⟨e,X,?_⟩
  have eq : t * (graph X).submatrix e.symm id = b * r := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv t ht,Matrix.one_mul]
  change (t * _)ᵀ * diagonal d * (t * _) = 0
  rw [eq,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ bᵀ,
    Matrix.mul_assoc,← Matrix.mul_assoc _ b,Matrix.mul_assoc rᵀ _ b,hz,Matrix.mul_zero,Matrix.zero_mul]

#print axioms pivot_graph
#print axioms geometric_graph
end H4.Generic.IncidenceChart
end
