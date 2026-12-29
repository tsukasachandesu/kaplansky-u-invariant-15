import H4TowerNine
import H4EulerChern

/-! # 補正を押す前に五つの商束作用を源で評価する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}


open H4.Stacks433.EulerGeometry H4.Work.T05.Weight PointCut H4.Work.T09.Direct
attribute [local instance] IndexDegree.model_proper
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable (f) (W : Source (proj f))

/-- 六平面の射影束を W に引き戻す。 -/
def sourceQ (i : ℕ) : AddMonoid.End (CH W.Y 0) :=
  letI := charZero_stage f
  letI := source_noetherian (proj f) W
  momAt 0 (crossed (bundle f) W) ((hyperplane f).pull (across (bundle f) W)) (5+i)

theorem sourceQ_push (i : ℕ) (x : CH W.Y 0) :
    properPush W.f (Work.T03.descend _ W) 0 (sourceQ f W i x) =
      Q f i (properPush W.f (Work.T03.descend _ W) 0 x) := by
  have := charZero_stage f
  have := source_noetherian (proj f) W
  rw [quotient_moments,A4.moments,A3.hyper_eq]
  exact moment_change_at 0 rfl (bundle f) (crossed (bundle f) W) (hyperplane f)
    (Work.T03.descend _ W) (across_square (bundle f) W) (5+i) x

theorem list_push (l : List ℕ) (x : CH W.Y 0) :
    properPush W.f (Work.T03.descend _ W) 0 (applyList (sourceQ f W) l x) =
      applyList (Q f) l (properPush W.f (Work.T03.descend _ W) 0 x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change properPush _ _ _ (applyList (sourceQ f W) l (sourceQ f W (i+1) x)) = _
    rw [ih,sourceQ_push]
    rfl

def sourceDegree : CH W.Y 0 →+ ℤ :=
  (cycleDegree (W.f ≫ₘ proj f)
    ((Work.T03.descend _ W).comp W.f (proj f) (Work.T03.criterion (𝟙 _) (proj f)))).comp
      (applyList (sourceQ f W) [2,3,4,5,6])

theorem degree_push (x : CH W.Y 0) :
    fiveDegree f (properPush W.f (Work.T03.descend _ W) 0 x) = sourceDegree f W x := by
  rw [fiveDegree,AddMonoidHom.comp_apply,← list_push]
  unfold sourceDegree degreeOn cycleDegree
  simp only [AddMonoidHom.comp_apply]
  rw [properPush_comp,AddMonoidHom.comp_apply]

#check degree_push
#print axioms sourceQ_push
#print axioms list_push
#print axioms degree_push
end H4.Stacks433.TowerNine
end
