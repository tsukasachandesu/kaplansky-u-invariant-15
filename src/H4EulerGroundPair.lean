import H4EulerGroundLow

/-!
# C₁ と C₂ の法 8 の三成分

分裂先での作用素の等式。基本類に評価する前の式なので、
さらに切断を合成した場合にも同じ補正項を使える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.LM.BaseChange
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground.Split
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000

attribute [local instance] noethStage stageIntegral rootsChar
open H4.Stacks433.Two.Euler

variable {F : Type} [Field F] (f : K₀ →+* F)

def oneAction : AddMonoid.End (Carrier (model f)) :=
  let a := q₈ f
  Truncated.multiply (Q f 1) (a 1^4 + 2*a 1*a 3)
    (4*a 1^7 + 2*a 1^3*a 4 + 2*a 1^2*a 5)

def twoAction : AddMonoid.End (Carrier (model f)) :=
  let a := q₈ f
  Truncated.multiply (Q f 2)
    (a 1^3*a 2 + a 1^2*a 3 + a 1*a 4 + a 5 + a 2*a 3) 0

theorem low_actions (h : LowTerms (q₈ f)) :
    sectionOp f 6 = oneAction f ∧ sectionOp f 7 = twoAction f := by
  constructor
  · rw [show 6=5+1 by decide,field_formula,h.one₁,h.one₂]
    rfl
  · rw [show 7=5+2 by decide,field_formula,h.two₁,h.two₂]
    rfl

theorem split_actions :
    let g := (Family.inclusion f).comp f
    splitOp f 6 = oneAction g ∧ splitOp f 7 = twoAction g :=
  low_actions _ (split_precision f)

theorem closed_actions [IsAlgClosed F] :
    sectionOp f 6 = oneAction f ∧ sectionOp f 7 = twoAction f :=
  low_actions _ (closed_precision f)

#print axioms split_actions
#print axioms closed_actions

end H4.Stacks433.Two.Ground.Split
end
