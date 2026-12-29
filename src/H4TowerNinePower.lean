import H4TowerNine

/-! # 第 9 測定値では Q₁ の第八冪が法 8 で消える -/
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

open H4.Stacks433.Two H4.Stacks433.Two.Euler
open H4.Stacks433.Two.Ground.TopNumbers H4.Work.T05.Weight
open H4.Generic.Cycles.Low H4.CommonField.Eighth H4.Work.T09.Direct
open H4.Stacks433.EulerGeometry
set_option maxRecDepth 4096

private theorem numeric :
    let a := exponent (dualFactors 9) + exponent (List.replicate 8 0)
    0 < numbers.order a ∧ numbers.value a = 12144128 := by decide +kernel

theorem power_degree [IsAlgClosed F] (f : K₀ →+* F) :
    fiveDegree f (applyList (Ground.Q f) (List.replicate 8 0) (basePoint f)) = 12144128 := by
  have h := (closed_value f _ numeric.1).trans numeric.2
  rw [TopNumbers.integral,product _ (TopNumbers.commute f),monomial_list f _ (dual_bound 9),
    monomial_list f _ (show ∀ i ∈ List.replicate 8 0, i < 8 by decide)] at h
  exact h

theorem power_measure [IsAlgClosed F] (f : K₀ →+* F) :
    rawTest f (closed_even f) 9
      (applyList (Ground.Q f) (List.replicate 8 0) (basePoint f)) = 379504 := by
  have hx : basePoint f ∈ degree (model f) 0 0 := by
    refine ⟨_,single_hom ?_,rfl⟩
    rw [Nat.cast_zero,Order.coheight_eq_zero]
    exact fun _ _ => genericPoint_specializes _
  have hd : applyList (Ground.Q f) (List.replicate 8 0) (basePoint f) ∈
      degree (model f) 0 (Direct.index 9).1 := apply_degree f (List.replicate 8 0) hx
  rw [rawTest,AddMonoidHom.comp_apply,TopNumbers.select,projectCH_fix _ hd]
  change fiveDegree f (applyList (Ground.Q f) (List.replicate 8 0) (basePoint f)) / 32 = _
  rw [power_degree]
  decide

theorem square_zero (τ : Symmetric.F →+* ℂ) :
    H4.FlagTests.modEight (rawTest _ (closed_even (H4.CommonField.root τ)) 9)
      (targetSquare τ).2.2 = 0 := by
  change H4.FlagTests.modEight _ (reduce 8 (targetWord τ (List.replicate 8 0))) = 0
  rw [modEight_reduce,actual_word,power_measure]
  decide

#check power_degree
#print axioms power_degree
#print axioms power_measure
#print axioms square_zero
end H4.Stacks433.TowerNine
end
