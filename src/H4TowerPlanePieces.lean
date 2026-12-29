import H4TowerPlaneBranches

/-! # 任意の体拡大で基本類と一次補正を同じ滑らかな源の和に分解する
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
local infixr:80 " ≫ₛᵢ " => CategoryStruct.comp
set_option maxHeartbeats 1400000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open H4.Stacks433.Two.Ground

theorem Realized.finsum [CharZero F] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of F)} [Smooth p] {d : ℤ} {ι : Type*}
    (s : Finset ι) (x y : ι → CH P 0) (h : ∀ i, Realized p d (x i) (y i)) :
    Realized p d (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Realized.zero (p:=p) (d:=d))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add ih

variable (f : K₀ →+* F) (j : F →+* E) (A : Source (proj f))
    {U : Scheme.{0}} {r : U ⟶ A.Y} {g : U ⟶ model (j.comp f)}
    (sq : IsPullback r g A.f (modelMap f j rfl))

include sq in
theorem pieces :
    letI := charZero_stage f
    letI := charZero_stage (j.comp f)
    Realized (proj (j.comp f)) (Corrected.codim A)
      (baseRes f j 0 (baseClass A)) (baseRes f j 0 (correction A)) := by
  classical
  have := charZero_stage f
  have := charZero_stage (j.comp f)
  have := source_noetherian (proj f) A
  have pb := model_square f j rfl
  have outer := sq.paste_vert pb
  have : Smooth (g ≫ₛᵢ proj (j.comp f)) := MorphismProperty.of_isPullback outer inferInstance
  have : IsProper g := MorphismProperty.of_isPullback sq inferInstance
  have : AlgebraicGeometry.IsNoetherian U := Hironaka.isNoetherian_of_locallyOfFiniteType g
  have : Flat r := MorphismProperty.of_isPullback outer.flip (Gr.fpqc_field j).1.2
  letI : Fintype (irreducibleComponents U) :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α:=↥U)).fintype
  choose B i ho hc he ran dim using indexed_source pb A sq
  let R := onChow r 0 (principal_of_field outer 0)
  let L (c) := (Low.openChow (i c) 0).comp R
  have push (z : CH A.Y 0) :
      baseRes f j 0 (sendAt 0 A z) = ∑ c, sendAt 0 (B c) (L c z) := by
    obtain ⟨w,rfl⟩ := cl_surj 0 z
    have e := congrArg (cl 0) ((Family.field_push pb sq w).trans
      (push_pieces B i g he ran (pullCycle r w)))
    rw [map_sum] at e
    exact e
  let a := prime 0 (genericPoint A.Y)
  rw [baseClass,correction,push,push]
  apply Realized.finsum
  intro c
  have := source_noetherian (proj (j.comp f)) (B c)
  have unit : L c a = prime 0 (genericPoint (B c).Y) := open_unit r (i c) 0 (principal_of_field outer 0)
  have move := (Todd.commute (L c) (tangentAt A 0) (tangentAt (B c) 0)
    (branch_tangent f j A sq (B c) (i c) (he c)) a).1
  change Realized _ _ (sendAt 0 (B c) (L c a)) (sendAt 0 (B c) (L c (Todd.t (tangentAt A 0) a)))
  rw [move,unit]
  exact .src (B c) (dim c)

theorem source_over :
    letI := charZero_stage f
    letI := charZero_stage (j.comp f)
    Realized (proj (j.comp f)) (Corrected.codim A)
      (baseRes f j 0 (baseClass A)) (baseRes f j 0 (correction A)) :=
  pieces f j A (IsPullback.of_hasPullback A.f (modelMap f j rfl))

#print axioms Realized.finsum
#print axioms pieces
#print axioms source_over
end H4.Stacks433.Plane
end
