import H4TowerNewtonTests

/-! # 直交関係と階数六の等式を同じ可換環に移す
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
open scoped IsMulCommutative
set_option synthInstance.maxHeartbeats 100000
variable (f : K₀ →+* F)
section
variable {R : Type} [CommRing R] (a : ℕ → R)
  (h : a 0 = 1) (stop : ∀ i, 9 ≤ i → a i = 0)
  (alt : ∀ n, 4 ≤ n → Polar.alternating a n = 0)

include h alt in
theorem newton_square3 : a 3^2 = 2 * (a 6 - a 1*a 5 + a 2*a 4) := by
  have eq := alt 6 (by decide)
  norm_num [Polar.alternating,Finset.sum_range_succ,h] at eq
  linear_combination -eq

include h alt in
theorem newton_square4 : a 4^2 = 2 * (a 1*a 7 - a 8 - a 2*a 6 + a 3*a 5) := by
  have eq := alt 8 (by decide)
  norm_num [Polar.alternating,Finset.sum_range_succ,h] at eq
  linear_combination eq

include stop alt

theorem newton_square5 : a 5^2 = 2 * (a 2*a 8 - a 3*a 7 + a 4*a 6) := by
  have eq := alt 10 (by decide)
  norm_num [Polar.alternating,Finset.sum_range_succ,stop 9 (by decide),stop 10 (by decide)] at eq
  linear_combination -eq

theorem newton_square6 : a 6^2 = 2 * (a 5*a 7 - a 4*a 8) := by
  have eq := alt 12 (by decide)
  norm_num [Polar.alternating,Finset.sum_range_succ,stop 9 (by decide),stop 10 (by decide),stop 11 (by decide),stop 12 (by decide)] at eq
  linear_combination eq

theorem newton_square7 : a 7^2 = 2 * (a 6*a 8) := by
  have eq := alt 14 (by decide)
  norm_num [Polar.alternating,Finset.sum_range_succ,stop 9 (by decide),stop 10 (by decide),stop 11 (by decide),stop 12 (by decide),stop 13 (by decide),stop 14 (by decide)] at eq
  linear_combination -eq
end

theorem elem_zero : elem f 0 = 1 := by
  apply (Ops f).subtype_injective
  have e := quotientAt_unit f 0
  rw [quotientAt_integral] at e
  exact e

theorem elem_stop (i : ℕ) (hi : 9 ≤ i) : elem f i = 0 := by
  apply (Ops f).subtype_injective
  exact quotient_stop f hi

theorem elem_alt (n : ℕ) (hn : 4 ≤ n) : Polar.alternating (elem f) n = 0 := by
  apply (Ops f).subtype_injective
  simp only [Polar.alternating,map_sum,map_mul,map_pow,map_neg,map_one,map_zero]
  exact orthogonal_quotient f hn

theorem elem_pair :
    let b := elem f
    let δ := b 1 ^ 2 - 2*b 2
    δ^3*b 1 + δ^2*b 3 + δ*b 5 + b 7 = 0 ∧
    δ^4 + δ^3*b 2 + δ^2*b 4 + δ*b 6 + b 8 = 0 := by
  have seven := reciprocal_rank f 0 7 (by decide)
  have eight := reciprocal_rank f 0 8 (by decide)
  have h := Polar.rank_relations (quotientAt f 0) (quotientAt_unit f 0)
    (quotientAt_commute f 0 1 2) (fun _ => rank_three f 0) seven eight
  rw [quotientAt_integral] at h
  dsimp only
  constructor
  · apply (Ops f).subtype_injective
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
    exact h.1
  · apply (Ops f).subtype_injective
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
    exact h.2

theorem eighth_ninth (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f)))
    (x : CH (model f) 0) :
    (2:ℤ) ∣ (splitTests f).D 8 (restriction f 0 x) - Rational.measure f 9 x := by
  have h := row_eight f x
  have e12 : (32:ℤ) ∣ 16*Rational.measure f 12 x := index_measure f idx (by decide) 12 x
  have e17 : (32:ℤ) ∣ 16*Rational.measure f 17 x := index_measure f idx (by decide) 17 x
  have e18 : (32:ℤ) ∣ 16*Rational.measure f 18 x := index_measure f idx (by decide) 18 x
  omega

theorem eighth_64 (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f)))
    (x : CH (model f) 0) :
    (2:ℤ) ∣ (splitTests f).D 8 (restriction f 0 x) ↔
      (64:ℤ) ∣ Rational.numerator f [2,3,4,5,6] (TopNumbers.select f 8 x) := by
  have h := eighth_ninth f idx x
  have e : 32*Rational.measure f 9 x =
      Rational.numerator f [2,3,4,5,6] (TopNumbers.select f 8 x) :=
    scaled_measure f 9 x
  omega

#print axioms elem_alt
#print axioms elem_pair
#print axioms eighth_ninth
#print axioms eighth_64
end H4.Stacks433.EightNine
end
