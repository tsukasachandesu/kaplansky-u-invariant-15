import H4EulerSpreadSource
import H4Work03ProperNorm

/-! # 一般点でグラフ閉包の強解消を変更しないための滑らかな開 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.LM H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
variable {E : Type} [Field E]

theorem smooth_open [IsIntegral X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (a : Spec (.of E) ⟶ X) [Flat a] [IsPreimmersion a] [IsDominant a] :
    ∃ (U : Scheme.{0}) (j : Spec (.of E) ⟶ U) (t : U ⟶ Spec (.of k)),
      Flat j ∧ IsPreimmersion j ∧ Smooth t ∧ j ≫ₘ t = a ≫ₘ s := by
  let D := s.smoothLocus
  have ht : a ⁻¹ᵁ D = ⊤ := by
    apply top_unique
    intro x _
    change a x ∈ s.smoothLocus
    rw [Subsingleton.elim x (genericPoint _),generic_image]
    exact s.genericPoint_mem_smoothLocus_of_perfectField
  have h : Set.range a ⊆ Set.range D.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact show x ∈ a ⁻¹ᵁ D from ht.symm ▸ trivial
  let j := IsOpenImmersion.lift D.ι a h
  have e : j ≫ₘ D.ι = a := IsOpenImmersion.lift_fac _ _ _
  have pb : IsPullback j (𝟙 _) D.ι a := IsOpenImmersion.isPullback j _ _ _
    (by rw [e,Category.id_comp]) (by simp [ht]; symm; apply top_unique; intro x _; exact ⟨x,rfl⟩)
  refine ⟨D,j,D.ι ≫ₘ s,MorphismProperty.of_isPullback pb.flip inferInstance,
    MorphismProperty.of_isPullback pb.flip inferInstance,?_,by rw [← Category.assoc,e]⟩
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
  exact D.ι_preimage_self

#print axioms smooth_open
end H4.Stacks433.Eq10
end
