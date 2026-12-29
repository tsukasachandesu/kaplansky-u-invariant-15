import H4GenericResolution
import H4Resolution
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# 一般ファイバー上の閉部分スキームの延長

一般点の像の被約閉包を使う。引き戻しが元の閉部分スキームと同じ台を
持つことと、引き戻しも被約であることを別々に示す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace H4.Generic

variable {A B Z T : Scheme.{0}}

/-- 被約な二つの閉部分スキームは台が等しければ同型。 -/
private theorem isoOfRange [AlgebraicGeometry.IsReduced A] [AlgebraicGeometry.IsReduced B]
    (i : A ⟶ T) (j : B ⟶ T) [IsClosedImmersion i] [IsClosedImmersion j]
    (h : Set.range i = Set.range j) :
    ∃ e : A ≅ B, e.hom ≫ j = i := by
  have : Surjective (pullback.fst i j) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst, ← h]
    exact Set.eq_univ_of_forall fun x ↦ Set.mem_range_self x
  have : Surjective (pullback.snd i j) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_snd, h]
    exact Set.eq_univ_of_forall fun x ↦ Set.mem_range_self x
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst i j)
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i j)
  refine ⟨(asIso (pullback.fst i j)).symm ≪≫ asIso (pullback.snd i j), ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc,
    ← pullback.condition, IsIso.inv_hom_id_assoc]

private theorem reducedAlong (j : B ⟶ A) [Flat j] [IsPreimmersion j]
    [AlgebraicGeometry.IsReduced A] : AlgebraicGeometry.IsReduced B := by
  have : ∀ x : B, _root_.IsReduced (B.presheaf.stalk x) := by
    intro x
    have := stalkIso j x
    exact isReduced_of_injective (inv (j.stalkMap x)).hom
      (ConcreteCategory.bijective_of_isIso _).1
  exact isReduced_of_isReduced_stalk B

set_option backward.isDefEq.respectTransparency false in
/-- 平坦な前埋め込みに沿う引き戻しで、閉包から元の整スキームを復元する。 -/
theorem spreadClosed [IsIntegral Z] (j : B ⟶ A) [Flat j] [IsPreimmersion j]
    (i : Z ⟶ B) [IsClosedImmersion i] :
    ∃ (T : Scheme.{0}) (t : T ⟶ A) (u : Z ⟶ T),
      IsIntegral T ∧ IsClosedImmersion t ∧ IsPullback u i t j := by
  obtain ⟨T, t, hT, ht, he⟩ := LM.existsIntegralClosure ((i ≫ j) (genericPoint Z))
  have hr : Set.range t = closure (j '' Set.range i) := by
    have ht' := ((genericPoint_spec T).image t.continuous).def
    have hi' := ((genericPoint_spec Z).image (i ≫ j).continuous).def
    rw [he, Set.image_univ, t.isClosedMap.isClosed_range.closure_eq] at ht'
    rw [Set.image_univ, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp] at hi'
    exact ht'.symm.trans hi'
  have hh : Set.range (pullback.snd t j) = Set.range i := by
    rw [Scheme.Pullback.range_snd, hr,
      ← j.isEmbedding.closure_eq_preimage_closure_image, i.isClosedMap.isClosed_range.closure_eq]
  have := reducedAlong (pullback.fst t j)
  obtain ⟨e, h⟩ := isoOfRange i (pullback.snd t j) hh.symm
  refine ⟨T, t, e.hom ≫ pullback.fst t j, hT, ht, .of_iso_pullback ⟨?_⟩ e rfl h⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, h]

#print axioms spreadClosed
end H4.Generic
end
