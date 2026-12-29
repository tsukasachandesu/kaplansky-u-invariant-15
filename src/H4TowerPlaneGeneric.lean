import H4MovingIntersection
import H4Work05SpanDegree
import H4SeedFree

/-! # アフィンパラメータによる入射の一般切断
一般点への制限は平坦な前埋め込みなので、非空なら整性と次元公式を同じ
引き戻しで得られる。切断の次元と、元の源の係数拡大の次元に共通に使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic H4.LM
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 640000
variable {k : Type} [Field k] {I : Type} [Fintype I]
    {X Y T : Scheme.{0}} [IsIntegral Y]

theorem affine_height (k : Type) [Field k] (I : Type) [Fintype I] :
    (Order.height (genericPoint 𝔸(I; Spec (CommRingCat.of k)))).toNat = Fintype.card I := by
  have e := H4.Generic.Cycles.Frame.Rank.dimension (𝟙 (Spec (CommRingCat.of k)))
    (H4.Generic.Cycles.Diagonal.free_rank I (Spec (CommRingCat.of k)))
  have h : Order.height (genericPoint (Spec (CommRingCat.of k))) = 0 :=
    Order.height_eq_zero.mpr fun _ _ => le_of_eq (Subsingleton.elim _ _)
  simpa only [h,ENat.toNat_zero,zero_add] using e

variable {a : Y ⟶ 𝔸(I; Spec (CommRingCat.of k))} {r : T ⟶ Y} {q : T ⟶ Spec (𝔸(I; Spec (CommRingCat.of k))).functionField}
    (sq : IsPullback r q a (eta 𝔸(I; Spec (CommRingCat.of k))))

include sq in
omit [Fintype I] in
theorem generic_integral [Nonempty T] : IsIntegral T := by
  have : Flat (eta 𝔸(I; Spec (CommRingCat.of k))) := flatStalk _ _
  have : Flat r := by rw [← sq.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion r := by rw [← sq.isoPullback_hom_fst]; infer_instance
  exact H4.Work.T05.Degree.integral_slice r

include sq in
theorem generic_dim [IsIntegral T] [LocallyOfFiniteType (a ≫ (𝔸(I; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)))] :
    (Order.height (genericPoint Y)).toNat =
      (Order.height (genericPoint T)).toNat + Fintype.card I := by
  have : Flat (eta 𝔸(I; Spec (CommRingCat.of k))) := flatStalk _ _
  have : Flat r := by rw [← sq.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion r := by rw [← sq.isoPullback_hom_fst]; infer_instance
  have : LocallyOfFiniteType a := locallyOfFiniteType_of_comp _ (𝔸(I; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
  have : LocallyOfFiniteType q := by rw [← sq.isoPullback_hom_snd]; infer_instance
  rw [generic_dimension (𝔸(I; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) (a ≫ (𝔸(I; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))) q r (sq.w_assoc (𝔸(I; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))),affine_height,Nat.add_comm]

include sq in
omit [IsIntegral Y] [Fintype I] in
theorem generic_smooth [CharZero k] [Smooth (a ≫ (𝔸(I; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)))] : Smooth q := by
  have : LocallyOfFiniteType a := locallyOfFiniteType_of_comp _ (𝔸(I; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
  have := H4.Work.Moving.generic_smooth (𝔸(I; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) a
  rw [← sq.isoPullback_hom_snd]
  infer_instance

include sq in
theorem generic_cut [CharZero k] [Smooth (a ≫ (𝔸(I; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)))] [Nonempty T] [IsIntegral X]
    (card : Fintype.card I = 56)
    (dim : (Order.height (genericPoint Y)).toNat =
      (Order.height (genericPoint X)).toNat + 49) :
    ∃ _ : IsIntegral T, Smooth q ∧ (Order.height (genericPoint X)).toNat =
      (Order.height (genericPoint T)).toNat + 7 := by
  have ht := generic_integral sq
  refine ⟨ht,generic_smooth sq,?_⟩
  have e := generic_dim sq
  omega

#check generic_dim
#check generic_cut
#print axioms generic_integral
#print axioms generic_dim
#print axioms generic_smooth
#print axioms generic_cut
end H4.Stacks433.Plane
end
