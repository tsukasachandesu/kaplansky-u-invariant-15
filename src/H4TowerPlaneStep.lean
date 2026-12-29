import H4TowerPlaneMoment
import H4TowerPlaneRoots
import H4TowerPlaneDimension
import H4EulerLift

/-! # 任意の滑らかな源に対する一段の入射と二等分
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

theorem derivative_over (j : F →+* E) (i : ℕ) (x : CH (model f) 0) :
    baseRes f j 0 (derivative f i x) =
      derivative (j.comp f) i (baseRes f j 0 x) := by
  have h := (transport_polynomials (baseRes f j 0) (PointCut.op f)
    (PointCut.op (j.comp f)) (base_quotient f j) 5 i x).1
  rw [derivative_eq,derivative_eq,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.nsmul_apply,AddMonoidHom.nsmul_apply,map_sub,map_nsmul,h]
  exact congrArg (fun z => firstPolynomial (PointCut.op (j.comp f)) i (baseRes f j 0 x) -
    (7:ℕ) • z) (base_quotient f j (i+3) x)

theorem incidence_grade (W : Source (proj f)) (n : ℕ) :
    letI := charZero_stage f
    Corrected.codim (composite W (crossed (bundle f) W)) + ↑(7+n:ℕ) =
      Corrected.codim W + ↑(2+n : ℕ) := by
  have := charZero_stage f
  let V := crossed (bundle f) W
  have chart := across_charts (bundle f) W (hyperplane f) (atlas f)
  have h := Fiber.relative_dim V _ chart
  have e : Corrected.codim V = -5 := by
    unfold Corrected.codim Source.dim
    unfold A4.RelativeDim at h
    omega
  rw [codim_comp,e]
  omega

/-- No genericity or transversality hypothesis on W. -/
theorem source_step (s : Pairs (Kap15.coeff f) 0 7) (W : Source (proj f)) (n : ℕ) :
    letI := charZero_stage f
    let j := Axes.inclusion F
    let g := j.comp f
    letI := charZero_stage g
    Twice (proj g) (Corrected.codim W + ↑(2+n:ℕ))
      (baseRes f j 0 (Q f (2+n) (baseClass W)))
      (baseRes f j 0 (Q f (2+n) (correction W) + derivative f (2+n) (baseClass W))) := by
  have := charZero_stage f
  let j := Axes.inclusion F
  let g := j.comp f
  have := charZero_stage g
  obtain ⟨W',u,sq,dim⟩ := move_source f W
  obtain ⟨gen,h⟩ := incidence f s W W' sq
  let V := composite W' (crossed (bundle g) W')
  let L := (hyperplane g).pull (EulerGeometry.across (bundle g) W')
  have a := plane_half V L gen h n
  have hd : Corrected.codim W' = Corrected.codim W := by
    rw [Corrected.codim,Corrected.codim,model_dimension,model_dimension,dim]
  have h₀ : baseRes f j 0 (baseClass W) = baseClass W' := move_top f j W W' sq
  have h₁ : baseRes f j 0 (correction W) = correction W' := move_first f j W W' sq
  rw [incidence_grade g W',hd,(moment g W' n).1,(moment g W' n).2] at a
  dsimp only
  rw [map_add,base_quotient,base_quotient,derivative_over,h₀,h₁]
  exact a

#print axioms derivative_over
#print axioms incidence_grade
#print axioms source_step
end H4.Stacks433.Plane
end
