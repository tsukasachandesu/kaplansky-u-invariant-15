import H4TowerNinePush
import H4TowerNineSources
import H4EulerGroundClasses

/-! # D5 の補正項を滑らかな源の上の整数で評価する -/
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


open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Universal
open H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.Cotangent
attribute [local instance] IndexDegree.model_proper
open H4.Generic.Cycles.Low
variable (f) (W : Source (proj f))
local notation "T" => D5.terms @D5.allModels f

theorem pushed_degree {n : ℕ} (hn : Corrected.codim W + n = 8)
    {x : CH W.Y 0} (hx : x ∈ degree W.Y 0 n) :
    properPush W.f (Work.T03.descend _ W) 0 x ∈ degree (model f) 0 8 := by
  obtain ⟨z,hz,rfl⟩ := hx
  apply Low.of_primes ((degree (model f) 0 8).comap (properPush W.f (Work.T03.descend _ W) 0)) z
  intro y hy
  change properPush W.f (Work.T03.descend _ W) 0 (prime 0 y) ∈ degree (model f) 0 8
  have eq : properPush W.f (Work.T03.descend _ W) 0 (prime 0 y) =
      (residueDegree W.f y : ℤ) • prime 0 (W.f y) := properPush_single _ _ _ _
  rw [eq]
  by_cases h : residueDegree W.f y = 0
  · rw [h,Nat.cast_zero,zero_zsmul]
    exact AddSubgroup.zero_mem _
  apply (degree (model f) 0 8).zsmul_mem
  refine ⟨_,single_hom ?_,rfl⟩
  apply (Low.codim_iff (proj f) (W.f y) 8).mp
  have c := (Low.codim_iff (CategoryStruct.comp W.f (proj f)) y n).mpr (hz y hy)
  unfold Corrected.pointCodim at c ⊢
  rw [ResidueHeight.height_image (proj f) W.f y h]
  unfold Corrected.codim Source.dim at hn
  omega

abbrev firstClass : CH W.Y 0 :=
  letI := charZero_stage f
  Todd.t (tangentAt W 0) (prime 0 (genericPoint W.Y))

abbrev secondClass : CH W.Y 0 :=
  letI := charZero_stage f
  Todd.t2 (tangentAt W 0) (prime 0 (genericPoint W.Y))

theorem class_grades :
    firstClass f W ∈ degree W.Y 0 3 ∧ secondClass f W ∈ degree W.Y 0 6 := by
  have := charZero_stage f
  have := source_noetherian (proj f) W
  have hp : prime 0 (genericPoint W.Y) ∈ degree W.Y 0 0 := by
    refine ⟨_,single_hom ?_,rfl⟩
    apply (Low.codim_iff (CategoryStruct.comp W.f (proj f)) _ 0).mp
    simp [Corrected.pointCodim]
  exact todd_degree (tangentAt W 0)
    (fun i {_} {_} hx => act_degree _ _ 0 i hx) hp

theorem corrections :
    reduce 8 (properPush W.f (Work.T03.descend _ W) 0 (firstClass f W)) = (T W).1 ∧
    reduce 8 (properPush W.f (Work.T03.descend _ W) 0 (secondClass f W)) = (T W).2 := by
  have := charZero_stage f
  have := source_noetherian (proj f) W
  let b := cap (models (proj f)) projections W
  let x := prime 0 (genericPoint W.Y)
  have h := Todd.commute (reduce 8) (tangentAt W 0) b (cap_of_smooth (proj f) W) x
  unfold firstClass secondClass
  rw [← properPush_reduce,← properPush_reduce,h.1,h.2]
  exact ⟨rfl,rfl⟩

#check corrections
#print axioms pushed_degree
#print axioms class_grades
#print axioms corrections
end H4.Stacks433.TowerNine
end
