import H4SeedGrClosure
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # 六段の射影閉包と平坦な基底変換 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Compactification
open H4.LM H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

local infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp

section
variable {U V X Y : Scheme.{0}} {u : U ⟶ V} {j : U ⟶ X} {k : V ⟶ Y} {f : X ⟶ Y}

theorem image_dense (k : V ⟶ Y) [QuasiCompact k] : IsSchemeTheoreticallyDominant k.toImage := by
  have : IsIso k.toImage.imageι := by
    apply IsClosedImmersion.isIso_of_ker_eq (k.toImage.imageι ≫ k.imageι) k.imageι _ rfl
    refine le_antisymm ?_ (Scheme.Hom.le_ker_comp _ _)
    have e := Scheme.Hom.le_ker_comp k.toImage.toImage (k.toImage.imageι ≫ k.imageι)
    rw [← Category.assoc,Scheme.Hom.toImage_imageι,Scheme.Hom.toImage_imageι] at e
    exact e.trans (Scheme.IdealSheafData.ker_subschemeι k.ker).ge
  rw [isSchemeTheoreticallyDominant_iff,← Scheme.IdealSheafData.ker_subschemeι k.toImage.ker]
  exact Scheme.Hom.ker_eq_bot_of_isIso k.toImage.imageι

/-- 平坦な引き戻しは概形論的像を保つ。像内の稠密な射を引き戻し、
    その核が零イデアルであることを使う。 -/
theorem image_square (sq : IsPullback u j k f) [Flat f] [QuasiCompact k]
    [QuasiCompact j] :
    ∃ r : j.image ⟶ k.image, IsPullback r j.imageι k.imageι f := by
  have ej : j.imageι.ker = j.ker := Scheme.IdealSheafData.ker_subschemeι _
  have dom := image_dense k
  let a := pullback.snd f k.imageι
  let b := pullback.fst f k.imageι
  have : Flat a := by unfold a; infer_instance
  have outer : IsPullback u j (k.toImage ≫ k.imageι) f := by
    rw [Scheme.Hom.toImage_imageι]; exact sq
  let l := pullback.lift j (u ≫ k.toImage) (by rw [Category.assoc,Scheme.Hom.toImage_imageι,sq.w.symm])
  have lb : l ≫ₘ b = j := pullback.lift_fst ..
  have hl : IsPullback u l k.toImage a :=
    IsPullback.of_bot (by rw [lb]; exact outer) (pullback.lift_snd ..).symm
      (IsPullback.of_hasPullback f k.imageι).flip
  have := IsSchemeTheoreticallyDominant.of_isPullback hl
  have e : b.ker = j.imageι.ker := by
    rw [ej,← lb,Scheme.Hom.ker_comp,l.ker_eq_bot,Scheme.IdealSheafData.map_bot]
  let t := IsClosedImmersion.lift b j.imageι e.le
  have ht : t ≫ₘ b = j.imageι := IsClosedImmersion.lift_fac ..
  refine ⟨t ≫ a,(isPullback_of_isClosedImmersion _ _ _ _ ?_ ?_).flip⟩
  · rw [← ht,Category.assoc,Category.assoc]
    exact congrArg (t ≫ ·) pullback.condition
  · rw [← e,show b = pullback.fst f k.imageι by rfl,Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
end
end H4.Work.T05.OnFiber.Compactification
end
