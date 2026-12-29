import H4EighthColumn

/-! # 通常の第 8 Chern 類を入射の 2 倍と同じ試験で読む
整数 Chow 群での 2 倍公式を使わず、試験束上の基本類に作用させる。
-/
noncomputable section
open AlgebraicGeometry TopologicalSpace Kap15 H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Work.T04 H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane
open H4.Work.T09.Direct H4.Work.T17
open H4.Work.T05.Weight
namespace H4.CommonField.Eighth.Sweeps
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
attribute [local instance] integral_model model_noetherian
variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    (S : Sweeps τ E) (Q : CH (Target τ) 0)

/-- 通常の Chern 類の、基本類での制限だけを使う。 -/
def Ordinary : Prop :=
  Q ∈ degree (Target τ) 0 8 ∧ ∀ a b (h : Shape a b), 2 ≤ a+b →
    let B := S.row a b h
    B.move Q = fiberC B.qp B.π B.line 8 (start B.π)

theorem measure_ordinary (q : S.Ordinary Q) (i : Fin 20) (r : Fin 3) (hr : r ≤ (index i).2.2) :
    S.R (index i).1 (index i).2.1 r Q = if i = 8 then 2 else 0 := by
  have use : Used (index i).1 (index i).2.1 r := ⟨i,rfl,rfl,hr⟩
  rw [R,dif_pos use]
  let B := S.row _ _ (shape_used _ _ _ use)
  by_cases hm : (index i).1 = 8
  · have ha : (index i).1 - (index i).2.1 - r.val + r.val =
        (index i).1 - (index i).2.1 := by have := sizes i; omega
    have lo : 2 ≤ (index i).1 - (index i).2.1 - r.val + r.val := by
      rw [ha,hm]
      have : (index i).2.1 ≤ 6 := (show ∀ j, (index j).2.1 ≤ 6 by decide) i
      omega
    have e : B.measure (index i).1 (index i).2.1 Q =
        cycleDegree B.q B.descent (expand (cut B.qp B.π B.line) (factors 8) 0 0 (6-(index i).2.1)) := by
      unfold Trial.measure
      rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
        project_on_degree _ _ _ q.1,if_pos hm.symm,q.2 _ _ _ lo,← class_formula]
      rfl
    rw [e]
    by_cases hi : i = 8
    · have eq := (show ∀ i : Fin 20, ∀ r : Fin 3, r ≤ (index i).2.2 → i = 8 →
          (index 8).2.1 = (index i).2.1 ∧ scale (factors 8) * lead r (index 8).2.2 = 2 by
        decide) i r hr hi
      obtain ⟨x,hx,hd⟩ := cut_top B.qp B.π B.line rfl B.charts.fiber
      have one : cycleDegree B.q B.descent (prime 0 x) = 1 := by
        refine (cycleDegree_single B.q B.descent x 1).trans ?_
        rw [hd,Nat.cast_one,mul_one]
      rw [top_class _ _ _ i 8 r ha rfl hr hm.symm eq.1,hx,map_zsmul,one,zsmul_eq_mul,
        mul_one,eq.2,if_pos hi,Int.cast_id]
    · have lt := (show ∀ i : Fin 20, (index i).1 = 8 → i ≠ 8 → (index 8).2.1 < (index i).2.1
          by decide) i hm hi
      rw [short_class _ _ _ i 8 ha hm.symm lt,map_zero,if_neg hi]
  · have ne : i ≠ 8 := fun h => hm (h ▸ rfl)
    unfold Trial.measure
    simp only [AddMonoidHom.comp_apply,project_on_degree _ _ _ q.1,if_neg (Ne.symm hm),
      map_zero,if_neg ne]

theorem read_ordinary (q : S.Ordinary Q) (i : Fin 20) :
    H4.Work.T09.Direct.read S.moments.tests i (reduce 8 Q) =
      if i = 8 then 2 else 0 := by
  have h := S.read_equal Q ((2:ℤ) • incidence (root τ) (axis τ).val) (by
    intro j k hk
    rw [S.measure_ordinary Q q j k hk,map_zsmul,S.measure_axis j k hk]
    split <;> norm_num) i
  rw [h,map_zsmul,map_zsmul,S.read_incidence]
  split <;> norm_num

#print axioms measure_ordinary
#print axioms read_ordinary
end H4.CommonField.Eighth.Sweeps
end
