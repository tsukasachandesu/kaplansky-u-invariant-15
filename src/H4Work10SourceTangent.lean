import H4Work10SourceMoment

/-! # 二つの接束の射影化の基底変換から補正源の制限を得る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
open Kap15.H4Coordinates.Cuts.Pencil
open scoped Classical TensorProduct
namespace H4.Work.T10
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open H4.Work.T17 H4.LM H4.LM.Corrected H4.LM.Truncated H4.Generic.IncidenceChart H4.Work.T06

variable {W X V : Scheme.{0}} {K L : Type} [Field K] [Field L] [CharZero K] [Infinite L]
    [IsIntegral X] [IsIntegral V] [AlgebraicGeometry.IsNoetherian V]
    {q : X ⟶ Spec (.of K)} {π : V ⟶ Spec (.of L)} {d : V ⟶ X} {u : K →+* L}
    [LocallyOfFiniteType q] [QuasiCompact q] [LocallyOfFiniteType π]
    (pb : IsPullback d π q (Spec.map (CommRingCat.ofHom u)))
    (A : Source q) {g : W ⟶ V} {r : W ⟶ A.Y} (sq : IsPullback r g A.f d)
    (M : Models q) (N : ∀ a : Source q, ProjectionNorm (a.f ≫ₛ q))
    (M' : Models π) (N' : ∀ b : Source π, ProjectionNorm (b.f ≫ₛ π))
include pb sq

theorem tangent_source_mem
    (D : ProjectionNorm q) (E : ProjectionNorm π)
    (hd : OnPrincipal d 8)
    (bundles : ∀ (B : Source π) (i : B.Y ⟶ W) [IsOpenImmersion i] [IsClosedImmersion i],
      i ≫ₛ g = B.f →
      OverLeaf (M A).1 (M' B).1 (i ≫ₛ r) ∧ OverLeaf (M A).2 (M' B).2 (i ≫ₛ r)) :
    restrictAll (onChow d 8 hd) ((corrected ((tangentData M N).data D).terms).gen A) ∈
      (corrected ((tangentData M' N').data E).terms).M (H4.LM.Corrected.codim A) := by
  have outer := sq.paste_vert pb
  have : IsProper g := MorphismProperty.of_isPullback sq inferInstance
  have : AlgebraicGeometry.IsNoetherian W := Hironaka.isNoetherian_of_locallyOfFiniteType g
  have := source_noetherian q A
  refine source_mem pb A sq _ _ hd (Family.principal_of_field outer 8) ?_
  intro B i ho hc he n z
  have := source_noetherian π B
  have e : maximalIn Set.univ (i (genericPoint B.Y)) := by
    refine ⟨trivial,fun w _ h => ?_⟩
    obtain ⟨y,b,rfl⟩ := Flat.generalizingMap i h
    exact congrArg i (Specializes.antisymm b (genericPoint_specializes y)).eq
  have d1 := component_height outer _ e
  rw [closed_height] at d1
  have d2 := component_height pb (genericPoint V) ⟨trivial,fun w _ b =>
    (Specializes.antisymm b (genericPoint_specializes w)).eq⟩
  obtain ⟨s,t⟩ := bundles B i he
  rw [leaf_eq outer,leaf_eq outer]
  exact Todd.virtual_natural _ _ _ _ _
    (leaf_chern outer i (M A).1 (M' B).1 ((N A).source _) ((N' B).source _) d1 s)
    (leaf_chern outer i (M A).2 (M' B).2 ((N A).source _) ((N' B).source _) d2 t) n z

#print axioms tangent_source_mem
end H4.Work.T10
end
