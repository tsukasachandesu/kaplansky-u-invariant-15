import H4TowerDeltaTotal
import H4BEtale

/-! # 総和を源上の整数サイクル一つの次数として表す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]


open Kaplansky
open H4.Generic.Cycles.Low
open H4.Work.T09.Direct TowerNine PointCut H4.Stacks433.EulerGeometry
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)
open H4.Work.T05.Weight
variable (W : Source (proj f))

/-- 係数が整数のまま、補正項と通常項の両方に用いる。 -/
def wordOn (i : Fin 20) : AddMonoid.End (CH W.Y 0) :=
  applyList (sourceQ f W) (dualFactors i)

def sourceDeg : CH W.Y 0 →+ ℤ :=
  cycleDegree (CategoryStruct.comp W.f (proj f))
    ((Work.T03.descend _ W).comp W.f (proj f) (Work.T03.criterion (𝟙 _) (proj f)))

/-- 余次元 25 の作用。補正の第一項と第二項に同じものを使う。 -/
def highOn : AddMonoid.End (CH W.Y 0) :=
  wordOn f W 9 + (2:ℤ) • (wordOn f W 12 + (5:ℤ) • wordOn f W 17 -
    (3:ℤ) • wordOn f W 18 - wordOn f W 10 - wordOn f W 16)

/-- 余次元 2 の源では、二つの項とも零サイクルとなる。 -/
def totalCycle : CH W.Y 0 :=
  highOn f W (secondClass f W) + (2:ℤ) • wordOn f W 0 (prime 0 (genericPoint W.Y)) -
    (4:ℤ) • wordOn f W 1 (prime 0 (genericPoint W.Y))

def sourceTotal : ℤ := sourceDeg f W (totalCycle f W)

def sourceFirst : ℤ := sourceDeg f W (highOn f W (firstClass f W))

local notation "πW" => properPush W.f (Work.T03.descend _ W) 0
local notation "termsW" => D5.terms @D5.allModels f

theorem word_push (i : Fin 20) (x : CH W.Y 0)
    (hx : πW x ∈ degree (model f) 0 (Direct.index i).1) :
    sourceDeg f W (wordOn f W i x) = num f i (πW x) := by
  rw [num,scaled_measure,TopNumbers.select,projectCH_fix _ hx,numerator,
    ← list_push]
  unfold wordOn sourceDeg degreeOn cycleDegree
  simp only [AddMonoidHom.comp_apply]
  rw [properPush_comp,AddMonoidHom.comp_apply]

theorem high_push (x : CH W.Y 0) (hx : πW x ∈ degree (model f) 0 8) :
    sourceDeg f W (highOn f W x) = adjusted f (πW x) := by
  change sourceDeg f W (wordOn f W 9 x + (2:ℤ) • (wordOn f W 12 x +
    (5:ℤ) • wordOn f W 17 x - (3:ℤ) • wordOn f W 18 x -
      wordOn f W 10 x - wordOn f W 16 x)) = _
  simp only [map_add,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id]
  rw [word_push f W 9 _ hx,word_push f W 12 _ hx,word_push f W 17 _ hx,
    word_push f W 18 _ hx,word_push f W 10 _ hx,word_push f W 16 _ hx,
    adjusted,extra,slice_measure]
  rfl

theorem total_source (hw : Corrected.codim W = 2) :
    sourceTotal f W = total f (W.degree • prime 0 W.image) (πW (secondClass f W)) := by
  have top : πW (prime 0 (genericPoint W.Y)) = W.degree • prime 0 W.image := by
    rw [H4.Stacks433.B.degree_residue]
    exact properPush_single W.f (Work.T03.descend _ W) 0 _
  have htop : πW (prime 0 (genericPoint W.Y)) ∈ degree (model f) 0 2 := by
    rw [top]
    by_cases h : W.degree = 0
    · rw [h,zero_zsmul]; exact AddSubgroup.zero_mem _
    apply AddSubgroup.zsmul_mem
    refine ⟨_,single_hom ?_,rfl⟩
    apply (Low.codim_iff (proj f) W.image 2).mp
    exact (pointCodim_image W h).trans hw
  have ht := pushed_degree f W (by rw [hw]; decide : Corrected.codim W + (6:ℕ) = 8)
    (class_grades f W).2
  rw [sourceTotal,totalCycle,map_sub,map_add,map_zsmul,map_zsmul,
    high_push f W _ ht,word_push f W 0 _ htop,word_push f W 1 _ htop,top,total]
  simp only [zsmul_eq_mul,Int.cast_id]

theorem first_source (hw : Corrected.codim W = 5) :
    sourceFirst f W = adjusted f (πW (firstClass f W)) :=
  high_push f W _ (pushed_degree f W (by rw [hw]; decide) (class_grades f W).1)

theorem source_criterion (hw : Corrected.codim W = 2) :
    reading f 8 (termsW W).2 + 4 * reading f 1 (W.degree • prime 8 W.image) = 0 ↔
      (256:ℤ) ∣ sourceTotal f W := by
  rw [total_source f W hw,← total_iff, (corrections f W).2,map_zsmul (reduce 8)]
  rfl

theorem plane_criterion (hw : Corrected.codim W = 2) :
    2 * reading f 8 (termsW W).2 = 0 ↔ (128:ℤ) ∣ sourceTotal f W := by
  rw [total_source f W hw,← total_twice_iff,(corrections f W).2]

theorem point_criterion (hw : Corrected.codim W = 5) :
    2 * reading f 8 (termsW W).1 = 0 ↔ (128:ℤ) ∣ sourceFirst f W := by
  rw [first_source f W hw,← twice_row,(corrections f W).1]

#check source_criterion
#check plane_criterion
#check point_criterion
#print axioms word_push
#print axioms high_push
#print axioms total_source
#print axioms first_source
#print axioms source_criterion
#print axioms plane_criterion
#print axioms point_criterion
end H4.Stacks433.TowerDelta
end
