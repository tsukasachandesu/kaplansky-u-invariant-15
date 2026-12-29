import H4TowerMiddleMoment
import H4TowerMiddleCayley

/-! # 六次の超平面関係を押す

P³ なら第三、P² なら第四の部分束 Chern 作用が符号付きで残る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.Two.Ground.TopNumbers
open H4.Work.T09 H4.Work.T09.Direct H4.FlagTests
namespace H4.Stacks433.EightNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

open H4.Work.T17
namespace Middle
variable (W : Source (Family.proj f))
local instance : AlgebraicGeometry.IsNoetherian W.Y := source_noetherian _ W
variable (r : ℕ)

abbrev total := composite W (space W.qp r)

theorem send_total (z : CH (total f W r).Y 0) :
    sendAt 0 (total f W r) z = sendAt 0 W (sendAt 0 (space W.qp r) z) :=
  DFunLike.congr_fun (properPush_comp (space W.qp r).f W.f
    (Work.T03.descend _ (space W.qp r)) (Work.T03.descend _ W) 0) z

def H : AddMonoid.End (CH (total f W r).Y 0) :=
  letI := charZero_stage f
  (-c₁ (space W.qp r) 0 (line W.qp r))

def polynomial : AddMonoid.End (CH (total f W r).Y 0) :=
  letI := charZero_stage f
  ∑ i ∈ Finset.range 7, sub f (total f W r) i * (H f W r)^(6-i)

theorem push (hr : r ≤ 6) (x : CH W.Y 0) :
    sendAt 0 (total f W r) (polynomial f W r (pullB (space W.qp r) 0 x)) =
      ((-1:ℤ)^r) • Two.Ground.U f (6-r) (sendAt 0 W x) := by
  have := charZero_stage f
  rw [polynomial,AddMonoidHom.coe_finsetSum,Finset.sum_apply,map_sum]
  have component (i : ℕ) (hi : i ∈ Finset.range 7) :
      sendAt 0 (total f W r)
        ((sub f (total f W r) i * (H f W r)^(6-i))
          (pullB (space W.qp r) 0 x)) =
        Two.Ground.U f i (sendAt 0 W (if 6-i = r then ((-1:ℤ)^r) • x else 0)) := by
    have h := Finset.mem_range.mp hi
    change sendAt 0 (total f W r) (sub f (total f W r) i
      (((-c₁ (space W.qp r) 0 (line W.qp r)) ^ (6-i)) (pullB (space W.qp r) 0 x))) = _
    rw [sub_push f _ (by omega : i ≤ 6),send_total,moment]
  rw [Finset.sum_congr rfl component, Finset.sum_eq_single (6-r)]
  · rw [if_pos (by omega),map_zsmul,map_zsmul]
  · intro i hi hn
    rw [if_neg (by have := Finset.mem_range.mp hi; omega),map_zero,map_zero]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

def number (z : CH (total f W r).Y 0) : ℤ :=
  cycleDegree (CategoryStruct.comp (total f W r).f (Family.proj f))
    ((Work.T03.descend _ (total f W r)).comp (total f W r).f (Family.proj f)
      (Work.T03.criterion (𝟙 _) (Family.proj f))) z

theorem number_push (hr : r ≤ 6) (x : CH W.Y 0) :
    number f W r (polynomial f W r (pullB (space W.qp r) 0 x)) =
      (-1:ℤ)^r * degreeOn f (Two.Ground.U f (6-r) (sendAt 0 W x)) := by
  have e := congrArg (degreeOn f) (push f W r hr x)
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id] at e
  rw [← e]
  unfold number degreeOn cycleDegree
  simp only [AddMonoidHom.comp_apply]
  rw [properPush_comp,AddMonoidHom.comp_apply]

#print axioms send_total
#print axioms push
#print axioms number_push
end Middle
end H4.Stacks433.EightNine
end
