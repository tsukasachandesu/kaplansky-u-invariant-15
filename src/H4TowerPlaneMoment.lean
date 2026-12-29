import H4TowerPlaneAlong
import H4TowerNewtonTests
import H4TowerNinePush

/-! # 入射切断を Newton の一次作用に同定する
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

theorem term_first {R : Type} [CommRing R] (a : ℕ → R) (i : ℕ) :
    H4.Tower.Newton.term a i = firstPolynomial a i - (7:ℕ) • a (i+3) := by
  simp only [H4.Tower.Newton.term,firstPolynomial,Todd.t,Todd.s3,nsmul_eq_mul]
  ring

def derivative (i : ℕ) := applyOp f (H4.Tower.Newton.term (elem f) i)

theorem derivative_eq (i : ℕ) :
    derivative f i = firstPolynomial (PointCut.op f) i - (7:ℕ) • PointCut.op f (i+3) := by
  rw [derivative,term_first,map_sub,map_nsmul]
  simp only [firstPolynomial,Todd.t,Todd.s3,map_sub,map_add,map_nsmul,map_mul,map_neg,
    map_pow,map_ofNat]
  rfl

variable (W : Source (proj f))

theorem derivative_push (n : ℕ) (x : CH W.Y 0) :
    sendAt 0 W (tangentTerm 5 (sourceQ f W) (2+n) x +
        n • sourceQ f W (2+n+3) x) =
      derivative f (2+n) (sendAt 0 W x) := by
  have h := (transport_polynomials (sendAt 0 W) (sourceQ f W) (PointCut.op f)
    (sourceQ_push f W) 5 (2+n) x).1
  rw [derivative_eq,tangentTerm,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.nsmul_apply,AddMonoidHom.nsmul_apply,map_add,map_sub,map_nsmul,map_nsmul,h,
    show 5+(2+n) = 7+n by omega]
  have e : sendAt 0 W (sourceQ f W (2+n+3) x) =
    PointCut.op f (2+n+3) (sendAt 0 W x) := sourceQ_push f W _ x
  rw [e,add_smul]
  abel

theorem moment (n : ℕ) :
    letI := charZero_stage f
    let D := composite W (crossed (bundle f) W)
    let L := (hyperplane f).pull (EulerGeometry.across (bundle f) W)
    powerTop D L (7+n) = Q f (2+n) (baseClass W) ∧
      planeFirst D L n =
        Q f (2+n) (correction W) + derivative f (2+n) (baseClass W) := by
  have := charZero_stage f
  have := source_noetherian (proj f) W
  let V := crossed (bundle f) W
  let D := composite W V
  let L := (hyperplane f).pull (EulerGeometry.across (bundle f) W)
  have c := across_charts (bundle f) W (hyperplane f) (atlas f)
  let z := prime 0 (genericPoint W.Y)
  have e (i : ℕ) := series_pair W V L c i
  dsimp only at e ⊢
  have same : seriesAt 0 V L 5 = sourceQ f W := rfl
  simp only [same] at e
  have eq : 7+n = 5+(2+n) := by omega
  have eq' : 7+n+3 = 5+(2+n+3) := by omega
  constructor
  · rw [eq,(e _).1]
    exact sourceQ_push f W _ z
  · rw [planeFirst,map_add,map_nsmul,eq',eq,(e _).2]
    have top := (e (2+n+3)).1
    rw [powerTop] at top
    rw [top,map_add,add_assoc,← map_nsmul,← map_add]
    refine Eq.trans (congrArg (fun w => sendAt 0 W (sourceQ f W (2+n)
        (Todd.t (tangentAt W 0) z)) + w) (derivative_push f W n z)) ?_
    exact congrArg (· + derivative f (2+n) (baseClass W)) (sourceQ_push f W _ _)

#print axioms term_first
#print axioms derivative_eq
#print axioms derivative_push
#print axioms moment
end H4.Stacks433.Plane
end
