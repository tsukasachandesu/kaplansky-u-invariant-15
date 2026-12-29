import H4EulerSpreadDifferential
import H4EulerSpreadDimension
import H4SeedTransport

/-! # 一般対称形式から失われる 120 方向と、開埋め込みでの空の族 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Generic.Cycles.Diagonal ResidueHeight

def same (k : Type) [Field k] : Parameters k (RingHom.id k) (Fin 0) where
  val := Fin.elim0
  generate _ h _ := h

def entries : Parameters ℚ (algebraMap ℚ Symmetric.F) Symmetric.Entries where
  val := Symmetric.entry
  generate L h t x := by
    have he : (L.toIntermediateField h) = ⊤ := Symmetric.generates _ t
    exact show x ∈ L.toIntermediateField h from he.symm ▸ IntermediateField.mem_top

theorem trans_basis : IsTranscendenceBasis ℚ Symmetric.entry := by
  have gen : IntermediateField.adjoin ℚ (Set.range Symmetric.entry) = ⊤ :=
    Symmetric.generates _ fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range Symmetric.entry)) Symmetric.F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,gen]
    have := Algebra.isIntegral_of_surjective (R:=(⊤ : IntermediateField ℚ Symmetric.F)) (B:=Symmetric.F)
      (fun x => ⟨⟨x,IntermediateField.mem_top⟩,rfl⟩)
    infer_instance
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ _
    Symmetric.independent.cardinalMk_le_trdeg

theorem entries_dim :
    (tr (Spec.map (CommRingCat.ofHom (algebraMap ℚ Symmetric.F)))).toNat =
      Fintype.card Symmetric.Entries := by
  rw [tr,Spec.preimage_map]
  change (Algebra.trdeg ℚ Symmetric.F).toNat = _
  rw [← trans_basis.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Cardinal.toNat_natCast]

theorem same_dim (k : Type) [Field k] :
    (tr (Spec.map (CommRingCat.ofHom (RingHom.id k)))).toNat = Fintype.card (Fin 0) := by
  rw [tr,Spec.preimage_map]
  change (Algebra.trdeg k k).toNat = _
  rw [trdeg_eq_zero]
  simp

#print axioms entries
#print axioms entries_dim
#print axioms same_dim

end H4.Stacks433.EulerGeometry.Spread
end
