import H4EulerIncidencePull
import H4EulerSpreadDimension
import H4SeedGrSmooth

/-!
# 階数 99 の入射束の射影閉包に一般ファイバーの源を延ばす

パラメータ射はアフィン部分にだけある。一般点と開埋め込みを合成し、
同じ源を保つ引き戻し正方形を作る。余次元を保ったまま閉包の補正類に
descend を適用する。源の補正順像の基底変換は別の問題。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.IAS H4.LM.Truncated H4.LM.Corrected
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Envelope.Incidence
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

abbrev toClosure : Gr.fiber ⟶ compact := inclusion Gr.π ≫ₘ incl

/-- 120 変数のパラメータ空間から有理数体への構造射。 -/
def parameterField : Spec (.of Symmetric.Base) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℚ →+* Symmetric.Base))

theorem parameter_smooth : Smooth parameterField := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr
    (show Algebra.Smooth ℚ Symmetric.Base from ⟨inferInstance, inferInstance⟩)

theorem closure_triangle :
    genericMap Gr.π ≫ₘ Symmetric.eta ≫ₘ parameterField = toClosure ≫ₘ overQ := by
  have uniq (f g : Gr.fiber ⟶ Spec (.of ℚ)) : f = g := by
    have eq : Segre.read f = Segre.read g := Subsingleton.elim _ _
    simpa only [Segre.write_read] using congrArg Segre.write eq
  exact uniq _ _

/-- 一般ファイバー上の任意の源を、元の射まで復元する同じ余次元の源に延長。 -/
theorem extend_generic (A : Source (genericMap Gr.π)) :
    ∃ (C : Source overQ) (u : A.Y ⟶ C.Y),
      IsPullback u A.f C.f toClosure ∧ codim C = codim A := by
  have : Smooth parameterField := parameter_smooth
  obtain ⟨C,u,hu⟩ := Spread.source overQ space.qp (genericMap Gr.π) toClosure
    Symmetric.eta parameterField closure_triangle A
  exact ⟨C,u,hu, Spread.codim overQ (genericMap Gr.π) toClosure
    (Symmetric.eta ≫ₘ parameterField) closure_triangle.symm A C u hu⟩

abbrev compactTerms := corrected (H4.Stacks433.B.canonical overQ)

/-- 一つの延長から定数項と二つの補正を同時に通常の Gr に戻す。
    余次元 d, d+3, d+6 に同じ操作が使える。 -/
theorem extend_descend (A : Source (genericMap Gr.π)) (i : Fin 3) :
    ∃ (C : Source overQ) (u : A.Y ⟶ C.Y),
      IsPullback u A.f C.f toClosure ∧ codim C = codim A ∧
      ∃ x ∈ (corrected (H4.Stacks433.B.canonical Gr.structureMap)).M
          (codim A - 3 * (i.val : ℤ)),
        Work.T06.lift (restrictFiber 8) ((compactTerms.v ^ i.val) (compactTerms.gen C)) =
          Work.T06.lift (fiberPull 8) x := by
  obtain ⟨C,u,hc,hd⟩ := extend_generic A
  refine ⟨C,u,hc,hd,descend ?_⟩
  exact Submodule.subset_span ⟨C,i.val,i.isLt,by rw [hd,sub_add_cancel],rfl⟩

#check extend_generic
#check extend_descend
#print axioms extend_generic
#print axioms extend_descend

end H4.Stacks433.EulerGeometry.Envelope.Incidence
end
