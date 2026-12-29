import H4TowerPlaneLeaf
import H4TowerPlaneChange

/-! # 分裂した源の各成分での接束の比較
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
open Kap15 H4.Generic.IncidenceChart H4.LM.BaseChange H4.Work.T10 H4.Work.T10.Family
open H4.Stacks433.Cotangent H4.Stacks433.D5
local infixr:80 " ≫ₗₛ " => CategoryStruct.comp
set_option maxHeartbeats 1400000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
section
variable [CharZero F] [CharZero E]
    {P T U : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian T]
    {p : P ⟶ Spec (.of F)} {q : T ⟶ Spec (.of E)}
    {s : X ⟶ Spec (.of F)} {t : Y ⟶ Spec (.of E)}
    [Smooth p] [Smooth q] [QuasiCompact p] [QuasiCompact q]
    {j : F →+* E} {d : U ⟶ P} [AlgebraicGeometry.IsNoetherian U]
    {π : U ⟶ Spec (.of E)} [LocallyOfFiniteType π] {v : Y ⟶ X} {a : P ⟶ X} {b : T ⟶ Y}
    (pb : IsPullback d π p (Spec.map (CommRingCat.ofHom j)))
    (l : T ⟶ U) [IsOpenImmersion l] [IsClosedImmersion l]

/-- 余接束の射影化の底が変わっても、同じ指数のモーメントを使える。 -/
theorem leaf_seg (A : Projectivization s p a) (B : Projectivization t q b)
    (c : Comparison A B v (l ≫ₗₛ d))
    (dim : Order.height (genericPoint Y) = Order.height (genericPoint X))
    (i : ℕ) (x : CH P 0) :
    onChow _ 0 (leaf_principal pb l 0) (segAt 0 A i x) =
      segAt 0 B i (onChow _ 0 (leaf_principal pb l 0) x) := by
  have := source_noetherian q B.space
  have e : c₁ B.space 0 B.hyperplane = c₁ B.space 0 (A.hyperplane.pull c.r) := by
    obtain ⟨u⟩ := c.change
    apply ext_prime
    intro y
    unfold c₁ Work.T06.first
    rw [Work.T04.first_prime,Work.T04.first_prime]
    exact (Frames.firstPrime_invariant _ u 0 y).symm
  have h := leaf_momAt pb l A.space B.space c.square A.hyperplane 0
    ((Order.height (genericPoint X)).toNat+i) x
  unfold segAt seriesAt momAt
  rw [dim,e]
  exact h
end
open H4.Work.T17
variable (f : K₀ →+* F) (j : F →+* E) (A : Source (proj f))
    {U : Scheme.{0}} [AlgebraicGeometry.IsNoetherian U] {r : U ⟶ A.Y} {g : U ⟶ model (j.comp f)}
    [Smooth (g ≫ₗₛ proj (j.comp f))]
    (sq : IsPullback r g A.f (modelMap f j rfl)) (B : Source (proj (j.comp f)))
    (i : B.Y ⟶ U) [IsOpenImmersion i] [IsClosedImmersion i] (he : i ≫ₗₛ g = B.f)

include he sq in
theorem branch_tangent (n : ℕ) (z : CH A.Y 0) :
    letI := charZero_stage f
    letI := charZero_stage (j.comp f)
    letI := source_noetherian (proj f) A
    letI := source_noetherian (proj (j.comp f)) B
    let R := onChow r 0 (principal_of_field (sq.paste_vert (model_square f j rfl)) 0)
    Low.openChow i 0 (R (tangentAt A 0 n z)) =
      tangentAt B 0 n (Low.openChow i 0 (R z)) := by
  have := charZero_stage f
  have := charZero_stage (j.comp f)
  have := source_noetherian (proj f) A
  have := source_noetherian (proj (j.comp f)) B
  let M := Cotangent.models (proj f)
  let N := Cotangent.models (proj (j.comp f))
  have pb := model_square f j rfl
  have outer := sq.paste_vert pb
  have e : maximalIn Set.univ (i (genericPoint B.Y)) := by
    refine ⟨trivial,fun w _ h => ?_⟩
    obtain ⟨y,b,rfl⟩ := Flat.generalizingMap i h
    exact congrArg i (Specializes.antisymm b (genericPoint_specializes y)).eq
  have d₁ := component_height outer _ e
  rw [closed_height] at d₁
  have d₂ := component_height pb (genericPoint _) ⟨trivial,fun w _ h =>
    (Specializes.antisymm h (genericPoint_specializes w)).eq⟩
  have hπ : i ≫ₗₛ g ≫ₗₛ proj (j.comp f) = B.f ≫ₗₛ proj (j.comp f) := by
    rw [← Category.assoc,he]
  have base : (i ≫ₗₛ r) ≫ₗₛ (A.f ≫ₗₛ proj f) =
      (B.f ≫ₗₛ proj (j.comp f)) ≫ₗₛ Spec.map (CommRingCat.ofHom j) := by
    rw [Category.assoc,outer.w,← Category.assoc,hπ]
  obtain ⟨a⟩ := compare_models (M A).1 (N B).1 base (j:=i ≫ₗₛ r)
    (by rw [Category.id_comp,Category.comp_id]) (matched_open outer i hπ)
  have comm : B.f ≫ₗₛ modelMap f j rfl = (i ≫ₗₛ r) ≫ₗₛ A.f := by
    rw [Category.assoc,sq.w,← Category.assoc,he]
  obtain ⟨b⟩ := compare_models (M A).2 (N B).2 pb.w comm (matched pb)
  dsimp only
  rw [leaf_eq outer,leaf_eq outer,← model_action 0 M A,← model_action 0 N B,
    virtual_act_at,virtual_act_at,A7.relativeSeries,A7.relativeSeries]
  apply Todd.virtual_natural
  · exact Todd.virtual_natural _ _ _ _ _ (fun _ _ => map_zero _) (leaf_seg outer i _ _ a d₁)
  · exact Todd.virtual_natural _ _ _ _ _ (fun _ _ => map_zero _) (leaf_seg outer i _ _ b d₂)

#print axioms leaf_seg
#print axioms branch_tangent
end H4.Stacks433.Plane
end
