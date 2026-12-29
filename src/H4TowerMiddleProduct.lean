import H4TowerEightNineRows
import H4EulerGroundEight

/-! # 旗の m₅ を部分束の第三・第四 Chern 作用に移す整数恒等式 -/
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

section
variable {R : Type} [Ring R]

private theorem step_product (a : ℕ → R) (h : a 0 = 1) (com : ∀ i j, Commute (a i) (a j))
    (high : ∀ n, 4 ≤ n → Polar.alternating a n = 0) :
    let u := Projective.chern a
    a 4 * a 3 * a 1 = u 4 * (a 1 * a 3) + u 3 * (u 2 * a 3) + u 2 * a 3^2 := by
  let δ := Polar.delta a
  let u := Projective.chern a
  have z : u 0 = 1 := Projective.chern_zero a h
  have one : u 1 = -a 1 := by
    have e := Projective.convolution a h 1
    norm_num [Finset.sum_range_succ,h,show Projective.chern a 0 = 1 from z] at e
    exact eq_neg_of_add_eq_zero_right e
  have s := Polar.two_step a h (com 1 2) high
  have two : u 2 = a 2 + δ := by
    have e := s 0
    change u 2 = (-1:R)^2 * a 2 + δ * u 0 at e
    simpa [z] using e
  have three : u 3 = -a 3 - δ * a 1 := by
    have e := s 1
    change u 3 = (-1:R)^3 * a 3 + δ * u 1 at e
    rw [one] at e
    norm_num [sub_eq_add_neg] at e ⊢
    exact e
  have four : u 4 = a 4 + δ * u 2 := by
    have e := s 2
    change u 4 = (-1:R)^4 * a 4 + δ * u 2 at e
    norm_num at e
    exact e
  have cm (i : ℕ) : Commute (u 2) (a i) := by
    rw [two]
    have h2 : Commute (2:R) (a i) := by
      rw [← one_add_one_eq_two]
      exact (Commute.one_left _).add_left (Commute.one_left _)
    exact (com 2 i).add_left (((com 1 i).pow_left 2).sub_left (h2.mul_left (com 2 i)))
  change a 4 * a 3 * a 1 = u 4 * (a 1 * a 3) + u 3 * (u 2 * a 3) + u 2 * a 3^2
  rw [mul_assoc,(com 3 1).eq,four,three,add_mul,sub_mul,neg_mul,
    mul_assoc δ (u 2),← mul_assoc (u 2), (cm 1).eq,
    ← mul_assoc (a 3) (u 2),← (cm 3).eq]
  noncomm_ring
end

theorem sub_quotient : Two.Ground.U f = Projective.chern (op f) := by
  have := charZero_stage f
  have e : Two.Ground.U f = coeffs (bundle f) (hyperplane f) 0 5 := classes_act _ _ (atlas f) 0
  unfold op
  rw [e,quotient_action,Projective.segre _ _ (atlas f)]

theorem middle_product :
    let a := op f
    let u : ℕ → AddMonoid.End (CH (model f) 0) := Two.Ground.U f
    a 4 * a 3 * a 1 = u 4 * (a 1 * a 3) + u 3 * (u 2 * a 3) + u 2 * a 3^2 := by
  rw [sub_quotient]
  exact step_product (op f) (by unfold op; rw [← quotientAt_integral,quotientAt_unit]) (Two.Ground.TopNumbers.commute f)
    (fun _ => orthogonal_quotient f)

#check middle_product
#print axioms sub_quotient
#print axioms middle_product
end H4.Stacks433.EightNine
end
