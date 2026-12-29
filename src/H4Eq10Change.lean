import H4Eq10Path
import H4EulerChern
import H4D5Smooth
import H4D3Moments

/-! # 同じ旗体への体変更と三成分に使う作用の可換性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.BaseChange H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.Stacks433.Cotangent H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
attribute [local instance] noethStage stageIntegral
variable {F E : Type} [Field F] [Field E]

section
variable [CharZero F] [CharZero E]
    {P T X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian T]
    {p : P ⟶ Spec (.of F)} {q : T ⟶ Spec (.of E)}
    {s : X ⟶ Spec (.of F)} {t : Y ⟶ Spec (.of E)}
    [Smooth p] [Smooth q] [QuasiCompact p] [QuasiCompact q]
    {j : F →+* E} {d : T ⟶ P} {v : Y ⟶ X} {a : P ⟶ X} {b : T ⟶ Y}
    (pb : IsPullback d q p (Spec.map (CommRingCat.ofHom j)))

/-- 余接束の射影化の底が変わっても、同じ指数のモーメントを使える。 -/
theorem move_seg (A : Projectivization s p a) (B : Projectivization t q b)
    (c : Comparison A B v d)
    (dim : Order.height (genericPoint Y) = Order.height (genericPoint X))
    (i : ℕ) (x : CH P 8) :
    onChow d 8 (principal_of_field pb 8) (segAt 8 A i x) =
      segAt 8 B i (onChow d 8 (principal_of_field pb 8) x) := by
  have := source_noetherian q B.space
  have e : c₁ B.space 8 B.hyperplane = c₁ B.space 8 (A.hyperplane.pull c.r) := by
    obtain ⟨u⟩ := c.change
    apply ext_prime
    intro y
    unfold c₁ Work.T06.first
    rw [Work.T04.first_prime,Work.T04.first_prime]
    exact (Frames.firstPrime_invariant _ u 8 y).symm
  have h := Stacks433.Moments.field_moments pb A.space B.space c.square A.hyperplane 8
    ((Order.height (genericPoint X)).toNat+i) x
  rw [A4.moments,A4.moments,A3.hyper_eq,A3.hyper_eq] at h
  unfold segAt seriesAt momAt
  rw [dim,e]
  exact h
end

variable (f : K₀ →+* F) (j : F →+* E) (W : Source (proj f)) (W' : Source (proj (j.comp f)))
    {u : W'.Y ⟶ W.Y} (sq : IsPullback u W'.f W.f (modelMap f j rfl))

theorem move_tangent (i : ℕ) (x : CH W.Y 8) :
    letI := charZero_stage f
    letI := charZero_stage (j.comp f)
    letI := source_noetherian (proj f) W
    letI := source_noetherian (proj (j.comp f)) W'
    let R := onChow u 8 (principal_of_field (sq.paste_vert (model_square f j rfl)) 8)
    R (tangentAt W 8 i x) = tangentAt W' 8 i (R x) := by
  have := charZero_stage f
  have := charZero_stage (j.comp f)
  have := source_noetherian (proj f) W
  have := source_noetherian (proj (j.comp f)) W'
  let M := Cotangent.models (proj f)
  let N := Cotangent.models (proj (j.comp f))
  have pb := model_square f j rfl
  have outer := sq.paste_vert pb
  have d₁ := component_height outer (genericPoint W'.Y) ⟨trivial,fun w _ h ↦
    (Specializes.antisymm h (genericPoint_specializes w)).eq⟩
  have d₂ := component_height pb (genericPoint _) ⟨trivial,fun w _ h ↦
    (Specializes.antisymm h (genericPoint_specializes w)).eq⟩
  obtain ⟨a⟩ := compare_models (M W).1 (N W').1 outer.w
    (j:=u) (by rw [Category.id_comp,Category.comp_id]) (matched outer)
  obtain ⟨b⟩ := compare_models (M W).2 (N W').2 pb.w sq.w.symm (matched pb)
  dsimp only
  rw [← model_action 8 M W,← model_action 8 N W',virtual_act_at,virtual_act_at]
  exact relative_natural _ (move_seg outer _ _ a d₁) (move_seg outer _ _ b d₂) i x

theorem move_push (x : CH W.Y 8) :
    letI := charZero_stage f
    letI := source_noetherian (proj f) W
    letI := source_noetherian (proj (j.comp f)) W'
    baseRes f j 8 (sendAt 8 W x) =
      sendAt 8 W' (onChow u 8 (principal_of_field (sq.paste_vert (model_square f j rfl)) 8) x) := by
  have := charZero_stage f
  have := source_noetherian (proj f) W
  have := source_noetherian (proj (j.comp f)) W'
  obtain ⟨w,rfl⟩ := cl_surj 8 x
  exact congrArg (cl 8) (Family.field_push (model_square f j rfl) sq w)

#print axioms move_tangent
#print axioms move_push
end H4.Stacks433.Eq10
end
