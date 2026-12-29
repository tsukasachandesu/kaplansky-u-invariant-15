import H4TowerScalar

/-! # 式 (8) で定数項を降ろした後に残る一つの値 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.LM.BaseChange H4.Work.T09 H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Work.T10 H4.Work.T10.Family H4.Work.T17 H4.CommonField
open H4.Stacks433.Eighth.ComplexModel
namespace H4.Stacks433.TowerScalar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
attribute [local instance] noethStage stageIntegral
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}
    {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ} {ρ : E →+* ℂ}

open Kap15.LowFlag
variable (g : F →+* E) (e : ρ.comp (g.comp f) = H4.CommonField.root τ)

/-- 各体の D5 模型での制限。座標の有効性はここでは使わない。 -/
theorem restrict_mem (x : Family.M₂ (@D5.terms @D5.allModels) f) :
    restrictAll (baseRes f g 8) x.val ∈ degreeTwo (D5.terms @D5.allModels (g.comp f)) := by
  have := charZero_stage f
  have := charZero_stage (g.comp f)
  have : Smooth (proj f) := inferInstanceAs (Smooth (pullback.fst (toBase f) Gr.groundMap))
  rw [degreeTwo_eq]
  refine maps_two (u:=D5.terms @D5.allModels f) (t:=D5.terms @D5.allModels (g.comp f))
    (baseRes f g 8) ?_ (identify (D5.terms @D5.allModels f) x).property
  intro a _
  exact D5.smooth_source_mem (model_square f g rfl) a
    (IsPullback.of_hasPullback a.f (modelMap f g rfl))
    (D5.allModels f) A3.projections (D5.allModels (g.comp f)) A3.projections
    (Work.T03.projection_norm _) (Work.T03.projection_norm _) (base_field f g 8)

/-- The image modulo twice the target suffices. This statement uses the ordinary
degree-two group on the two fixed models, without choosing corrected lifts. -/
def Covers (f : K₀ →+* F) (g : F →+* E) : Prop :=
  ∀ y : Two (model (g.comp f)), ∃ (x : Two (model f)) (z : Two (model (g.comp f))),
    y.val = baseRes f g 8 x.val + z.val + z.val

theorem covers_of_onto (r : Two (model f) →+ Two (model (g.comp f)))
    (hr : Function.Surjective r) (eq : ∀ x, (r x).val = baseRes f g 8 x.val) :
    Covers f g := by
  intro y
  obtain ⟨x,rfl⟩ := hr y
  exact ⟨x,0,by change _ = _ + 0 + 0; rw [eq,add_zero,add_zero]⟩

private theorem lift_two (u : Two (model f)) : ∃ x : Family.M₂ (@D5.terms @D5.allModels) f, x.val.1 = u.val := by
  obtain ⟨x,hx⟩ := twoMap_onto (reduction (D5.terms @D5.allModels f)) (resolve f) u
  exact ⟨(identify (D5.terms @D5.allModels f)).symm x,congrArg Subtype.val hx⟩

/-- 第 1 行は定数項が零なら消える。第 8 行の第二補正のみに帰着する。
    k = 1 は一般ファイバー、k = 2 は旗の体。 -/
theorem step_iff (cover : Covers f g) (k : ZMod 8)
    (prior : ∀ x : Family.M₂ (@D5.terms @D5.allModels) f, value (f:=f) (σ:=ρ.comp g) e x.val = 0) :
    (∀ y : Family.M₂ (@D5.terms @D5.allModels) (g.comp f), k * value e y.val = 0) ↔
    ∀ y : Family.M₂ (@D5.terms @D5.allModels) (g.comp f), y.val.1 = 0 → k * test e 8 y.val.2.2 = 0 := by
  constructor
  · intro all y hy
    simpa only [value,AddMonoidHom.coe_mk,ZeroHom.coe_mk,hy,map_zero,mul_zero,add_zero] using all y
  intro ker
  have split (y : Family.M₂ (@D5.terms @D5.allModels) (g.comp f)) :
      ∃ z : Family.M₂ (@D5.terms @D5.allModels) (g.comp f), k * value e y.val = 2 * (k * value e z.val) := by
    let T := D5.terms @D5.allModels (g.comp f)
    obtain ⟨u,w,hw⟩ := cover (twoMap (reduction T) (identify T y))
    obtain ⟨x,hx⟩ := lift_two u
    obtain ⟨z,hz⟩ := lift_two w
    let r : Family.M₂ (@D5.terms @D5.allModels) (g.comp f) := ⟨restrictAll (baseRes f g 8) x.val, restrict_mem g x⟩
    let t : Family.M₂ (@D5.terms @D5.allModels) (g.comp f) :=
      ⟨y.val - (r.val + z.val + z.val), (degreeTwo T).sub_mem y.property
        ((degreeTwo T).add_mem ((degreeTwo T).add_mem r.property z.property) z.property)⟩
    have ht : t.val.1 = 0 := by
      change y.val.1 - (baseRes f g 8 x.val.1 + z.val.1 + z.val.1) = 0
      rw [hx,hz,sub_eq_zero]
      exact hw
    have hzero : k * value e t.val = 0 := by
      change k * (test e 8 t.val.2.2 + 4 * test e 1 t.val.1) = 0
      rw [ht,map_zero,mul_zero,add_zero,ker t ht]
    have hr : value e r.val = 0 := (value_base g e x.val).trans (prior x)
    change k * value e (y.val - (r.val + z.val + z.val)) = 0 at hzero
    rw [map_sub,map_add,map_add,hr,zero_add,mul_sub,sub_eq_zero] at hzero
    exact ⟨z,hzero.trans (by ring)⟩
  intro y
  obtain ⟨z,hz⟩ := split y
  obtain ⟨u,hu⟩ := split z
  obtain ⟨v,hv⟩ := split u
  rw [hz,hu,hv,← mul_assoc,← mul_assoc,show (2:ZMod 8)*2*2 = 0 by decide,zero_mul]

#check step_iff
#print axioms restrict_mem
#print axioms covers_of_onto
#print axioms step_iff
end H4.Stacks433.TowerScalar
end
