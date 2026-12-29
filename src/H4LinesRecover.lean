import H4LinesEquation
import H4LinesEvaluate
import H4LinesVieta

/-! # 独立六直線上で普遍部分束の六つの整数係数を復元する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines.Rays
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.Stacks433.Two
open scoped Classical
variable {d : ℕ} {x : CH Gr.scheme 0}

/-- 境界の余次元より低い整数係数での延長。 -/
def extendGr (d : ℕ) (x : CH Gr.scheme 0) : CH six.Y 0 :=
  if h : d < 10 ∧ x ∈ degree Gr.scheme 0 d then
    ((comparison six 0 d h.1).symm ⟨spanPull six 0 x,span_degree six h.2⟩).val else 0

theorem extendGr_spec (hd : d < 10) (hx : x ∈ degree Gr.scheme 0 d) :
    extendGr d x ∈ degree six.Y 0 d ∧
    openChow (j six) 0 (extendGr d x) = spanPull six 0 x := by
  rw [extendGr,dif_pos (And.intro hd hx)]
  exact ⟨Subtype.property _,congrArg Subtype.val ((comparison six 0 d hd).apply_symm_apply _)⟩

theorem axis_degree (i : Fin 6) (k : ℕ) {y : CH six.Y 0} (hy : y ∈ degree six.Y 0 d) :
    (axis six i ^ k) y ∈ degree six.Y 0 (d+k) := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [pow_succ']
    exact (Work.T04.Hyperplane.bundle (six.proj i)).cap_mem 0 (Work.T04.kills six.qp _ _)
      (Low.graded_of_finiteType six.p) ih

/-- 制限先で得た六次関係式を積上の整数 Chow 群で回収する。 -/
theorem euler_product (hd : d ≤ 3) (hx : x ∈ degree Gr.scheme 0 d) (i : Fin 6) :
    ∑ k ∈ Finset.range 7, (axis six i ^ (6-k)) (extendGr (d+k) (C k x)) = 0 := by
  apply zero_of_restrict six 0 (d+6) (by omega)
  · apply AddSubgroup.sum_mem
    intro k hk
    rw [Finset.mem_range] at hk
    have e := axis_degree i (6-k) (extendGr_spec (by omega : d+k < 10) (C_degree k hx)).1
    rwa [show d+k+(6-k) = d+6 by omega] at e
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (six_roots six i x)
  intro k hk
  rw [Finset.mem_range] at hk
  exact (coord_open six.qp (qpD six) (j six) (six.proj i) 0 (6-k) _).trans
    (congrArg _ (extendGr_spec (by omega : d+k < 10) (C_degree k hx)).2)

def sample (v : Fin 6 → ℚ) (d : ℕ) (x : CH Gr.scheme 0) : ℚ :=
  measure 6 v d (extendGr d x)

theorem sample_euler (hd : d ≤ 3) (hx : x ∈ degree Gr.scheme 0 d) (v : Fin 6 → ℚ) (i : Fin 6) :
    ∑ k ∈ Finset.range 7, v i ^ (6-k) * sample v (d+k) (C k x) = 0 := by
  have e := congrArg (measure 6 v (d+6)) (euler_product hd hx i)
  rw [map_sum,map_zero] at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro k hk
  rw [Finset.mem_range] at hk
  have r := measure_pow v i (d+k) (6-k) (by omega) (extendGr (d+k) (C k x))
  rw [show d+k+(6-k) = d+6 by omega] at r
  exact r.symm

/-- 三次以下の任意の入力について、六つの作用を同じ評価で読む。 -/
theorem sample_chern (hd : d ≤ 3) (hx : x ∈ degree Gr.scheme 0 d)
    (v : Fin 6 → ℚ) (hv : Function.Injective v) (k : ℕ) (hk : k ≤ 6) :
    sample v (d+k) (C k x) = Vieta.signed v k * sample v d x :=
  Vieta.recover v hv (fun k => sample v (d+k) (C k x)) (sample_euler hd hx v) k hk

#check sample_chern
#print axioms euler_product
#print axioms sample_chern
end H4.Stacks433.EulerGeometry.Lines.Rays
end
