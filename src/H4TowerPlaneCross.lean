import H4EulerGroundChange
import H4EulerChern

/-! # 体拡大で源上の射影束と超平面束を同時に引き戻す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.LM H4.Work.T10 H4.Work.T10.Family
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Plane
local infixr:80 " ≫ₓ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]

theorem cross_square (f : K₀ →+* F) (j : F →+* E)
    (W : Source (proj f)) (W' : Source (proj (j.comp f)))
    {u : W'.Y ⟶ W.Y} (sq : IsPullback u W'.f W.f (modelMap f j rfl)) :
    ∃ d, IsPullback d ((crossed (bundle (j.comp f)) W').f ≫ₓ W'.f ≫ₓ proj (j.comp f))
        ((crossed (bundle f) W).f ≫ₓ W.f ≫ₓ proj f) (Spec.map (CommRingCat.ofHom j)) ∧
      ((hyperplane f).pull (EulerGeometry.across (bundle f) W)).pull d =
        (hyperplane (j.comp f)).pull (EulerGeometry.across (bundle (j.comp f)) W') := by
  obtain ⟨v,hv,sv⟩ := bundle_square f j
  have big := (across_square (bundle (j.comp f)) W').paste_horiz sv
  rw [← sq.w] at big
  have small := across_square (bundle f) W
  obtain ⟨d,hd,sd⟩ : ∃ d, d ≫ₓ EulerGeometry.across (bundle f) W = EulerGeometry.across (bundle (j.comp f)) W' ≫ₓ v ∧
      IsPullback d (crossed (bundle (j.comp f)) W').f (crossed (bundle f) W).f u :=
    ⟨_,small.lift_fst _ _ _,big.of_right' small⟩
  refine ⟨d,sd.paste_vert (sq.paste_vert (model_square f j rfl)),?_⟩
  have line_eq : (hyperplane f).pull v = hyperplane (j.comp f) := by
    change (line.pull (top f)).pull v = line.pull (top (j.comp f))
    rw [← hv,Line.pull_comp]
  rw [← Line.pull_comp,hd,Line.pull_comp,line_eq]

#check cross_square
#print axioms cross_square
end H4.Stacks433.Plane
end
