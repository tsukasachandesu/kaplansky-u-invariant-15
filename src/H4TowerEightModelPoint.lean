import H4TowerEightDegree
import H4Work09ModelIndex

/-! # 各体上での六本の枠と素サイクルの次数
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
theorem point_frame (K : Type) [Field K] (x : Spec (.of K) ⟶ model f) :
    HasFrame (m:=7) (Kap15.coeff f) (Spec.preimage (x ≫ proj f)).hom 6 := by
  apply ground_frame f (x ≫ H4.Work.T17.groundProjection f)
  rw [Category.assoc,H4.Work.T17.projection_over,← Category.assoc]
  let b := Spec.preimage (x ≫ proj f)
  change ((x ≫ proj f) ≫ H4.Work.T10.Family.toBase f) = Spec.map (CommRingCat.ofHom f ≫ b)
  rw [Spec.map_comp,show Spec.map b = (x ≫ proj f) from Spec.map_preimage _]

theorem residue_all {K : Type} [Field K] {b : X ⟶ Spec (.of K)} [IsProper b]
    (db : DivisorCriterion b) (eight : ∀ t : X, (8 : ℤ) ∣ cycleDegree b db (prime 0 t))
    (t : X) : 8 ∣ residueDegree b t := by
  have h := eight t
  change (8 : ℤ) ∣ cycleDegree b db (QuotientAddGroup.mk (Finsupp.single t 1)) at h
  rw [cycleDegree_single,mul_one] at h
  exact_mod_cast h

#print axioms point_frame
#print axioms residue_all
end H4.Tower.Eight
end
