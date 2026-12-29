import H4TowerEightModel
import H4TowerCayleySixteen

/-! # 十変数の実際のチャート上の八整除性
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

open Kap15 H4.Work.T09.IndexDegree
variable {X Y Z : Scheme.{0}} {P : Witness F}
open Topology TopologicalSpace
open Kap15.H4Coordinates Kap15.QuadricCycle.Chart
open H4.Generic H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.BaseChange
open Kap15.Index Kap15.Hilbert.OddSection
open H4.Generic.IncidenceChart Kap15.LowFlag
attribute [local instance] noethStage H4.Work.T09.Direct.integral_model model_proper
variable (f : K₀ →+* F)

open Kap15.Nine Kap15.H4Index
variable {a : Fin 10 → F} (ha : ∀ i, a i ≠ 0)
  (hd : IsSquare (-(∏ i, a i)))
  (s : SplitsThree (m:=8) (Kap15.coeff f) (tail a))
  (div : NoZeroDivisors (NineAlg (tail a)))
include ha hd s div

/-- 最後の十変数を三双曲平面の残りと揃えた場合の八整除性。 -/
theorem chart_degree :
    letI := charZero_stage f
    letI := chart_field (m:=7) a ha
    ∀ z : model ((algebraMap F (Chart (m:=7) a)).comp f),
      8 ∣ residueDegree (proj ((algebraMap F (Chart (m:=7) a)).comp f)) z := by
  have := charZero_stage f
  have := chart_field (m:=7) a ha
  have := (projective_integral_open (m:=7) a ha).1
  have := projectBase_geometricallyIntegral a ha
  have := LowFlag.proper a
  have idx := Cayley.index_fifteen s (fun i => ha i.succ) div
  obtain ⟨i,hi,he⟩ := exact_of_bound idx
  obtain ⟨j,hj,hc⟩ := oddStep (n:=7) (m:=7) (Kap15.coeff f) (Kap15.coeff_ne f) he a ha
  have lo : 3 ≤ j := by
    rcases hc with hj | ⟨hij,_⟩ <;> omega
  exact model_eight f (nextBase_pullback (m:=7) a ha (proj f)) ha hd s idx (hj.bound.weaken lo)

#print axioms chart_degree
end H4.Tower.Eight
end
