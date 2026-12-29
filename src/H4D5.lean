import H4A3
import H4CommonStep
import H4Work10SourceTangent

/-! # D5　体拡大に伴う補正生成元の制限

共通模型の change を実際の平坦引き戻しと同定する。各開閉成分での
二つの射影化と超平面の比較から、A3 と同じ補正項に対する src を得る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Product Kap15.H4Coordinates
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.LM.BaseChange
open H4.Work.T06 H4.Work.T10 H4.Work.T10.Family H4.Stacks433.A3
namespace H4.Stacks433.D5
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
attribute [local instance] H4.Work.T10.Family.noethStage

variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F} {g : F →+* E}
    {Y : Scheme.{0}} {q : Y ⟶ Spec (.of E)}
    (e : Y ≅ model (g.comp f)) (he : e.hom ≫ₛ proj (g.comp f) = q)

abbrev base : Y ⟶ model f := e.hom ≫ₛ modelMap f g rfl

include he in
theorem square :
    IsPullback (base e) q (proj f) (Spec.map (CommRingCat.ofHom g)) := by
  exact (model_square f g rfl).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [base]) (by simp [← he]) (by simp) (by simp)

theorem change_eq [AlgebraicGeometry.IsNoetherian Y] (hd : OnPrincipal (base e) 8) :
    CommonField.change e = onChow _ 8 hd := by
  have : Flat (modelMap f g rfl) :=
    MorphismProperty.of_isPullback (model_square f g rfl).flip (Gr.fpqc_field g).1.2
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := cl_surj 8 x
  change chowIso e.symm 8 (cl 8 (pullCycle (modelMap f g rfl) z)) =
    cl 8 (pullCycle (base e) z)
  rw [chowIso_cl,Iso.symm_inv,pull_comp]

variable [CharZero F] [CharZero E] [IsIntegral (model f)] [IsIntegral Y]
    [LocallyOfFiniteType q] [QuasiCompact q] [AlgebraicGeometry.IsNoetherian Y]
    (M : Models (proj f)) (N : Models q)

/-- 余次元に依存するのは比較する源の選択だけである。 -/
def compatible (A : Source (proj f)) : Prop :=
  ∀ (B : Source q) (i : B.Y ⟶ pullback A.f (base e))
    [IsOpenImmersion i] [IsClosedImmersion i], i ≫ₛ pullback.snd _ _ = B.f →
      OverLeaf (M A).1 (N B).1 (i ≫ₛ pullback.fst _ _) ∧
      OverLeaf (M A).2 (N B).2 (i ≫ₛ pullback.fst _ _)

include he in
theorem source (A : Source (proj f)) (h : compatible e M N A) :
    restrictAll (CommonField.change e) ((corrected (chernData M).terms).gen A) ∈
      (corrected (chernData N).terms).M (Corrected.codim A) := by
  have pb := square e he
  have hd := principal_of_field pb 8
  rw [change_eq e hd]
  exact tangent_source_mem pb A (IsPullback.of_hasPullback A.f (base e))
    M projections N projections (Work.T03.projection_norm _) (Work.T03.projection_norm _) hd h

include he in
theorem src (h : ∀ a : Source (proj f),
    Corrected.codim a = 2 ∨ Corrected.codim a = 5 ∨ Corrected.codim a = 8 → compatible e M N a) :
    ∀ a : Source (proj f), Corrected.codim a = 2 ∨ Corrected.codim a = 5 ∨ Corrected.codim a = 8 →
    restrictAll (CommonField.change e) ((corrected (chernData M).terms).gen a) ∈
      (corrected (chernData N).terms).M (Corrected.codim a) :=
  fun a ha => source e he M N a (h a ha)

#print axioms change_eq
#print axioms src
end H4.Stacks433.D5
end
