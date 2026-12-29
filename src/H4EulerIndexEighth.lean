import H4EulerIndexRange

/-!
# 第八行の偶奇は交点次数一つで決まる

塔で到達した体では、逆行列の第八行に現れる 12 項から第 9 番の
測定値を一回引くと偶数になる。分裂体上の Chow 基底を仮定しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
namespace H4.Stacks433.Two.Ground.Rational
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
attribute [local instance] noethStage stageIntegral rootsChar
variable {F K : Type} [Field F] [Field K]

open PointCut H4.Work.T09 Direct TopNumbers H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.Eighth.ComplexModel H4.Initial Kaplansky
variable {f : K₀ →+* F}
open H4.Work.T17 H4.FlagTests H4.Orthogonal H4.Orthogonal.BigCell
open H4.LM.BaseChange
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

theorem slice_measure (x : CH (model f) 0) :
    slice f x = 32 * measure f 9 x :=
  (scaled_measure f 9 x).symm

private def pick (t : ℤ × Fin 20) : ℤ := if t.2 = 9 then 1 else 0

set_option maxRecDepth 3000 in
private theorem eighth_terms : ((weights 8).map pick).sum = 1 ∧
    ∀ t ∈ weights 8, 2 * Direct.scale (dualFactors t.2) ∣
      (t.1 - pick t) * guaranteed 6 (dualFactors t.2) := by decide +kernel

theorem eighth_difference (hist : Reached F f) (x : CH (model f) 0) :
    2 ∣ (splitTests f).D 8 (restriction f 0 x) - measure f 9 x := by
  have := charZero_stage f
  have step (t : ℤ × Fin 20) (ht : t ∈ weights 8) :
      2 ∣ t.1 * measure f t.2 x - pick t * measure f 9 x := by
    let j := t.2
    have e : 2 * Direct.scale (dualFactors j) ∣ (t.1 - pick t) *
        (Direct.scale (dualFactors j) * measure f j x) :=
      dvd_trans (eighth_terms.2 t ht)
        (mul_dvd_mul_left _ (index_measure f ((index_tower hist).bound (coeff_ne f)) le_rfl j x))
    rw [mul_left_comm,mul_comm (2:ℤ)] at e
    have h := (mul_dvd_mul_iff_left (scale_ne _)).mp e
    have hp : pick t * measure f 9 x = pick t * measure f j x := by
      unfold pick
      split
      · rw [show j = 9 from ‹_›]
      simp
    rw [hp,← sub_mul]
    exact h
  have aux (l : List (ℤ × Fin 20)) (sub : l ⊆ weights 8) :
      2 ∣ (l.map (fun t => t.1 * measure f t.2 x)).sum - (l.map pick).sum * measure f 9 x := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have h := step t (sub (by simp))
      have e := ih (fun _ v => sub (List.mem_cons_of_mem _ v))
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
      omega
  rw [split_measure]
  simpa only [eighth_terms.1,one_mul] using aux (weights 8) (List.Subset.refl _)

theorem eighth_integer (hist : Reached F f) (x : CH (model f) 0) :
    (64:ℤ) ∣ slice f x ↔ 2 ∣ (splitTests f).D 8 (restriction f 0 x) := by
  rw [slice_measure]
  have h := eighth_difference f hist x
  omega

#print axioms slice_measure
#print axioms eighth_difference
#print axioms eighth_integer

end H4.Stacks433.Two.Ground.Rational
end
