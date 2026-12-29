import H4TowerPlaneGeneral
import H4TowerPlaneCross

/-! # 一般パラメータ体に移した滑らかな源の整性と次元 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.LM H4.Work.T10 H4.Work.T10.Family
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Plane
local infixr:80 " ≫ₚₓ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F : Type} [Field F]

/-- 一般パラメータ体では全引き戻しが整であり、成分を選ぶ必要がない。 -/
theorem move_source (f : K₀ →+* F) (W : Source (proj f)) :
    ∃ (W' : Source (proj ((Axes.inclusion F).comp f))) (u : W'.Y ⟶ W.Y),
      IsPullback u W'.f W.f (modelMap f (Axes.inclusion F) rfl) ∧ W'.dim = W.dim := by
  have := charZero_stage f
  let j := Axes.inclusion F
  let h := modelMap f j rfl
  let u := pullback.fst W.f h
  let v := pullback.snd W.f h
  have sq : IsPullback u v W.f h := .of_hasPullback _ _
  have pb := sq.paste_vert (model_square f j rfl)
  have : Surjective u := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field j).1.1
  have : Nonempty (pullback W.f h : Scheme.{0}) := ⟨(u.surjective (genericPoint _)).choose⟩
  have : IsIntegral (pullback W.f h) := Axes.base_integral pb
  have : Smooth (v ≫ₚₓ proj (j.comp f)) := MorphismProperty.of_isPullback pb inferInstance
  have : QuasiCompact (v ≫ₚₓ proj (j.comp f)) := MorphismProperty.of_isPullback pb inferInstance
  have : IsProper v := MorphismProperty.of_isPullback sq inferInstance
  let W' : Source (proj (j.comp f)) := {
    Y := pullback W.f h
    f := v
    qp := qp_field pb W.qp }
  exact ⟨W',u,sq,Axes.base_dimension pb⟩

#check move_source
#print axioms move_source
end H4.Stacks433.Plane
end
