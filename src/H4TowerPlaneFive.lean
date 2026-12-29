import H4TowerPlaneRepeat
import H4TowerNewtonSource

/-! # 五段で同じ源から 32 倍とその一次補正を得る
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open Kap15 H4.Generic.IncidenceChart H4.Work.T10 H4.Work.T10.Family
open H4.LM.BaseChange H4.Stacks433.A3 H4.Stacks433.Two.Ground
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.EightNine
open H4.Stacks433.TowerNine H4.Tower.Newton
open scoped IsMulCommutative
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1100000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F)
open H4.Work.T09 H4.Work.T17
attribute [local instance] IndexDegree.model_proper
open H4.Work.T09.Direct H4.Stacks433.Two.Ground.PointCut

private theorem backwards {R : Type} [CommRing R] (a : ℕ → R) :
    changeNine a =
      a 7 * a 6 * a 5 * a 4 * H4.Tower.Newton.term a 3 +
      a 7 * a 6 * a 5 * H4.Tower.Newton.term a 4 * a 3 +
      a 7 * a 6 * H4.Tower.Newton.term a 5 * a 4 * a 3 +
      a 7 * H4.Tower.Newton.term a 6 * a 5 * a 4 * a 3 +
      H4.Tower.Newton.term a 7 * a 6 * a 5 * a 4 * a 3 := by
  unfold changeNine
  ring

theorem five_words (x y : CH (model f) 0) :
    (steps f x y [5,4,3,2,1]).2 = applyList (Q f) [2,3,4,5,6] y + newtonNine f x := by
  rw [newtonNine,backwards]
  have plus (u v : AddMonoid.End (CH (model f) 0)) : (u + v) x = u x + v x := rfl
  simp only [steps,map_add,plus,← add_assoc]
  rfl

theorem five_step (W : Source (proj f)) (hd : Corrected.codim W = 5) :
    letI := charZero_stage f
    Scaled f 30 5 (applyList (Q f) [2,3,4,5,6] (baseClass W))
      (applyList (Q f) [2,3,4,5,6] (correction W) + newtonNine f (baseClass W)) := by
  have := charZero_stage f
  rw [← five_words]
  exact extract f (Realized.src W hd) [5,4,3,2,1]

theorem combined_step (W : Source (proj f)) (hd : Corrected.codim W = 5) :
    letI := charZero_stage f
    ∃ (K : Type) (_ : Field K) (j : F →+* K),
      Nonempty (Pairs (Kap15.coeff (j.comp f)) 0 7) ∧
      ∃ u v : CH (model (j.comp f)) 0,
        (letI := charZero_stage (j.comp f); Realized (proj (j.comp f)) 30 u v) ∧
        baseRes f j 0 (applyList (Q f) [2,3,4,5,6] (baseClass W)) = (32:ℤ) • u ∧
        combined f W = 32 * degreeOn (j.comp f) v := by
  have := charZero_stage f
  obtain ⟨K,k,j,s,u,v,h,eu,ev⟩ := five_step f W hd
  refine ⟨K,k,j,s,u,v,h,eu,?_⟩
  have e := TopNumbers.degree_base f j
    (applyList (Q f) [2,3,4,5,6] (correction W) + newtonNine f (baseClass W))
  rw [ev,map_zsmul,smul_eq_mul,map_add,show (2:ℤ)^5 = 32 by decide] at e
  rw [EightNine.combined,← TowerNine.degree_push]
  exact e.symm

#print axioms five_words
#print axioms five_step
#print axioms combined_step
end H4.Stacks433.Plane
end
