import H4TowerNewtonFlag
import H4TowerDeltaSource

/-! # 旗の余次元五の第一補正を同じ入射の交点式で測る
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
set_option maxHeartbeats 900000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
open H4.Generic.Cycles.Low H4.LM.BaseChange H4.Tower.Newton
set_option synthInstance.maxHeartbeats 100000
variable (f : K₀ →+* F)
open H4.LM.Corrected H4.Work.T17 TowerNine TowerDelta
variable (W : Source (proj f))

local notation "πW" => properPush W.f (Work.T03.descend _ W) 0
local notation "topW" => prime 0 (genericPoint W.Y)

theorem top_five (hw : Corrected.codim W = 5) :
    πW topW ∈ degree (model f) 0 5 := by
  have htop : πW topW = W.degree • prime 0 W.image := by
    rw [H4.Stacks433.B.degree_residue]
    exact properPush_single W.f (Work.T03.descend _ W) 0 _
  rw [htop]
  by_cases h : W.degree = 0
  · rw [h,zero_zsmul]
    exact AddSubgroup.zero_mem _
  apply AddSubgroup.zsmul_mem
  refine ⟨_,single_hom ?_,rfl⟩
  apply (Low.codim_iff (proj f) W.image 5).mp
  exact (pointCodim_image W h).trans hw

theorem adjusted_64 (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f)))
    (x : CH (model f) 0) :
    (64:ℤ) ∣ TowerDelta.adjusted f x ↔ (64:ℤ) ∣ Rational.slice f x := by
  have he : (2:ℤ) ∣ (splitTests f).D 8 (restriction f 0 x) ↔
      (64:ℤ) ∣ Rational.slice f x := eighth_64 f idx x
  rw [← he]
  have h := adjusted_mod f x
  omega

theorem first_64 (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f))) (hw : Corrected.codim W = 5) :
    (64:ℤ) ∣ sourceFirst f W ↔ (64:ℤ) ∣ sourceDegree f W (firstClass f W) := by
  rw [first_source f W hw,adjusted_64 f idx,
    slice_fix f (pushed_degree f W (by rw [hw]; decide) (class_grades f W).1),degree_push]

/-- 射影束の相対接束、切断の法束と、源の第一補正を一緒に評価する。 -/
def combined : ℤ :=
  sourceDegree f W (firstClass f W) + degreeOn f (newtonNine f (πW topW))

theorem combined_iff {f : K₀ →+* F} {t : Fin 16 → F}
    [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] {d : H4Index.Indices f t} (l : d.LastChart)
    (hist : Reached F f) (W : Source (proj (onFlag d))) (hw : Corrected.codim W = 5) :
    (64:ℤ) ∣ sourceFirst (onFlag d) W ↔ (64:ℤ) ∣ combined (onFlag d) W := by
  have h := flag_newton l hist (properPush W.f (Work.T03.descend _ W) 0
    (prime 0 (genericPoint W.Y)))
  rw [TopNumbers.select,projectCH_fix _ (top_five (onFlag d) W hw)] at h
  rw [first_64 (onFlag d) W (flag_index d hist) hw,combined]
  exact (dvd_add_left h).symm

#print axioms top_five
#print axioms adjusted_64
#print axioms first_64
#print axioms combined_iff
end H4.Stacks433.EightNine
end
