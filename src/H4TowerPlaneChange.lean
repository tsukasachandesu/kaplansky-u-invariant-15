import H4TowerPlaneCross
import H4TowerNineCorrections
import H4D5Smooth
import H4D3Moments

/-! # 体拡大した源の二つの余接束の作用と補正順像
射影化は両側で独立に選び、商直線の枠の変換を比較する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.BaseChange H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.Stacks433.Cotangent H4.Stacks433.EulerGeometry H4.Stacks433.TowerNine
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
attribute [local instance] noethStage stageIntegral rootsChar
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
    (i : ℕ) (x : CH P 0) :
    onChow d 0 (principal_of_field pb 0) (segAt 0 A i x) =
      segAt 0 B i (onChow d 0 (principal_of_field pb 0) x) := by
  have := source_noetherian q B.space
  have e : c₁ B.space 0 B.hyperplane = c₁ B.space 0 (A.hyperplane.pull c.r) := by
    obtain ⟨u⟩ := c.change
    apply ext_prime
    intro y
    unfold c₁ Work.T06.first
    rw [Work.T04.first_prime,Work.T04.first_prime]
    exact (Frames.firstPrime_invariant _ u 0 y).symm
  have h := Stacks433.Moments.field_moments pb A.space B.space c.square A.hyperplane 0
    ((Order.height (genericPoint X)).toNat+i) x
  rw [A4.moments,A4.moments,A3.hyper_eq,A3.hyper_eq] at h
  unfold segAt seriesAt momAt
  rw [dim,e]
  exact h
end

variable (f : K₀ →+* F) (j : F →+* E) (W : Source (proj f)) (W' : Source (proj (j.comp f)))
    {u : W'.Y ⟶ W.Y} (sq : IsPullback u W'.f W.f (modelMap f j rfl))

theorem move_tangent (i : ℕ) (x : CH W.Y 0) :
    letI := charZero_stage f
    letI := charZero_stage (j.comp f)
    letI := source_noetherian (proj f) W
    letI := source_noetherian (proj (j.comp f)) W'
    let R := onChow u 0 (principal_of_field (sq.paste_vert (model_square f j rfl)) 0)
    R (tangentAt W 0 i x) = tangentAt W' 0 i (R x) := by
  have := charZero_stage f
  have := charZero_stage (j.comp f)
  have := source_noetherian (proj f) W
  have := source_noetherian (proj (j.comp f)) W'
  let M := Cotangent.models (proj f)
  let N := Cotangent.models (proj (j.comp f))
  have pb := model_square f j rfl
  have outer := sq.paste_vert pb
  have d₁ := component_height outer (genericPoint W'.Y) ⟨trivial,fun w _ h =>
    (Specializes.antisymm h (genericPoint_specializes w)).eq⟩
  have d₂ := component_height pb (genericPoint _) ⟨trivial,fun w _ h =>
    (Specializes.antisymm h (genericPoint_specializes w)).eq⟩
  obtain ⟨a⟩ := compare_models (M W).1 (N W').1 outer.w
    (j:=u) (by rw [Category.id_comp,Category.comp_id]) (matched outer)
  obtain ⟨b⟩ := compare_models (M W).2 (N W').2 pb.w sq.w.symm (matched pb)
  dsimp only
  rw [← model_action 0 M W,← model_action 0 N W',virtual_act_at,virtual_act_at,A7.relativeSeries,
    A7.relativeSeries]
  apply Todd.virtual_natural
  · exact Todd.virtual_natural _ _ _ _ _ (fun _ _ => map_zero _) (move_seg outer _ _ a d₁)
  · exact Todd.virtual_natural _ _ _ _ _ (fun _ _ => map_zero _) (move_seg outer _ _ b d₂)

private theorem move_push (x : CH W.Y 0) :
    letI := charZero_stage f
    letI := source_noetherian (proj f) W
    letI := source_noetherian (proj (j.comp f)) W'
    baseRes f j 0 (sendAt 0 W x) =
      sendAt 0 W' (onChow u 0 (principal_of_field (sq.paste_vert (model_square f j rfl)) 0) x) := by
  have := charZero_stage f
  have := source_noetherian (proj f) W
  have := source_noetherian (proj (j.comp f)) W'
  obtain ⟨w,rfl⟩ := cl_surj 0 x
  exact congrArg (cl 0) (field_push (model_square f j rfl) sq w)

include sq in
theorem move_top :
    baseRes f j 0 (sendAt 0 W (prime 0 (genericPoint W.Y))) =
      sendAt 0 W' (prime 0 (genericPoint W'.Y)) := by
  have := charZero_stage f
  have := source_noetherian (proj f) W
  have := source_noetherian (proj (j.comp f)) W'
  exact (move_push f j W W' sq _).trans (congrArg (sendAt 0 W')
    (field_unit (sq.paste_vert (model_square f j rfl)) 0))

include sq in
private theorem move_both :
    baseRes f j 0 (sendAt 0 W (firstClass f W)) = sendAt 0 W' (firstClass (j.comp f) W') ∧
    baseRes f j 0 (sendAt 0 W (secondClass f W)) = sendAt 0 W' (secondClass (j.comp f) W') := by
  have := charZero_stage f
  have := charZero_stage (j.comp f)
  have := source_noetherian (proj f) W
  have := source_noetherian (proj (j.comp f)) W'
  have outer := sq.paste_vert (model_square f j rfl)
  have h := Todd.commute (onChow u 0 (principal_of_field outer 0)) (tangentAt W 0)
    (tangentAt W' 0) (move_tangent f j W W' sq) (prime 0 (genericPoint W.Y))
  rw [field_unit outer] at h
  exact ⟨(move_push f j W W' sq _).trans (congrArg (sendAt 0 W') h.1),
    (move_push f j W W' sq _).trans (congrArg (sendAt 0 W') h.2)⟩

include sq in
theorem move_first :
    baseRes f j 0 (sendAt 0 W (firstClass f W)) = sendAt 0 W' (firstClass (j.comp f) W') :=
  (move_both f j W W' sq).1

include sq in
theorem move_second :
    baseRes f j 0 (sendAt 0 W (secondClass f W)) = sendAt 0 W' (secondClass (j.comp f) W') :=
  (move_both f j W W' sq).2

#check move_top
#check move_first
#check move_second
#print axioms move_top
#print axioms move_first
#print axioms move_second
#check move_tangent
#print axioms move_tangent
end H4.Stacks433.Plane
end
