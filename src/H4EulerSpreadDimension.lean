import H4EulerSpreadSource
import H4EulerVertical

/-! # 平坦な前埋め込みに沿って余次元が保存される -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}

open ResidueHeight
variable [IsIntegral P] [IsIntegral V]

theorem heights (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (q : V ⟶ Spec (.of K)) [LocallyOfFiniteType q]
    (j : V ⟶ P) [IsPreimmersion j] [Flat j]
    (b : Spec (.of K) ⟶ Spec (.of k)) (w : j ≫ₘ p = q ≫ₘ b) :
    (Order.height (genericPoint P)).toNat =
      (tr b).toNat + (Order.height (genericPoint V)).toNat := by
  have := flatDominant j
  have h := tr_map p j (genericPoint V) (by rw [residueDegree_one]; decide)
  rw [generic_image,w,← Category.assoc,tr_comp] at h
  have h₀ : tr b < Cardinal.aleph0 := by
    apply lt_of_le_of_lt _ (tr_point_finite p (genericPoint P))
    rw [← h]
    exact le_self_add
  rw [tr_generic p,tr_generic q,ENat.toNat_natCast,ENat.toNat_natCast,← h,
    Cardinal.toNat_add h₀ (tr_point_finite q _)]

theorem codim (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (q : V ⟶ Spec (.of K)) [LocallyOfFiniteType q]
    (j : V ⟶ P) [IsPreimmersion j] [Flat j]
    (b : Spec (.of K) ⟶ Spec (.of k)) (w : j ≫ₘ p = q ≫ₘ b)
    (A : Source q) (C : Source p) (u : A.Y ⟶ C.Y) (h : IsPullback u A.f C.f j) :
    Corrected.codim C = Corrected.codim A := by
  have : Flat u := by rw [← h.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion u := by rw [← h.isoPullback_hom_fst]; infer_instance
  have h₁ := heights p q j b w
  have h₂ := heights (C.f ≫ₘ p) (A.f ≫ₘ q) u b (by rw [h.w_assoc,w,Category.assoc])
  unfold Corrected.codim Source.dim
  omega

#print axioms codim

end H4.Stacks433.EulerGeometry.Spread
end
