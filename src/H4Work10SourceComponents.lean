import H4Work10SourceDimension
import H4Work10ChernGround
import ResolutionCharZero.Principalization.Seq.SmoothComponentsDisjoint

/-! # 体拡大で分裂した滑らかな源の開閉成分を同じ余次元の源にする -/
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

open H4.Work.T17 H4.LM H4.LM.Corrected H4.LM.Truncated Topology TopologicalSpace
open H4.Generic.IncidenceChart

variable {W X V : Scheme.{0}} {K L : Type} [Field K] [Field L]
    {q : X ⟶ Spec (.of K)} {π : V ⟶ Spec (.of L)} {d : V ⟶ X} {u : K →+* L}

theorem generic_component {t : W} (ht : maximalIn Set.univ t) :
    closure {t} ∈ irreducibleComponents W := by
  refine ⟨isIrreducible_singleton.closure,?_⟩
  intro T hT le
  obtain ⟨v,hv⟩ := QuasiSober.sober hT.closure isClosed_closure
  have e : v = t := ht.2 v trivial
    (hv.specializes (subset_closure (le (subset_closure (Set.mem_singleton _)))))
  rw [← e,hv.def]
  exact subset_closure

theorem component_height [IsIntegral X] [LocallyOfFiniteType q] [QuasiCompact q]
    {f : W ⟶ X} {p : W ⟶ Spec (.of L)}
    (cart : IsPullback f p q (Spec.map (CommRingCat.ofHom u))) (t : W)
    (ht : maximalIn Set.univ t) :
    Order.height t = Order.height (genericPoint X) := by
  have : Flat f := MorphismProperty.of_isPullback cart.flip (Gr.fpqc_field u).1.2
  refine field_dimension cart t (fun w a _ => ht.2 w trivial a) ?_
  obtain ⟨w,b,e⟩ := Flat.generalizingMap f (genericPoint_specializes (f t))
  exact (congrArg f (ht.2 w trivial b)).symm.trans e

variable [IsIntegral X] [IsIntegral V] [LocallyOfFiniteType q] [QuasiCompact q]
    (pb : IsPullback d π q (Spec.map (CommRingCat.ofHom u)))
    (A : Source q) {g : W ⟶ V} {r : W ⟶ A.Y} (sq : IsPullback r g A.f d)

include pb sq in
theorem source_component (t : W) (ht : maximalIn Set.univ t) :
    ∃ (B : Source π) (i : B.Y ⟶ W), IsOpenImmersion i ∧ IsClosedImmersion i ∧
      i ≫ₛ g = B.f ∧ i (genericPoint B.Y) = t ∧ codim B = codim A := by
  have outer := sq.paste_vert pb
  have : Smooth (g ≫ₛ π) := MorphismProperty.of_isPullback outer inferInstance
  have : QuasiCompact (g ≫ₛ π) := MorphismProperty.of_isPullback outer inferInstance
  have : IsProper g := MorphismProperty.of_isPullback sq inferInstance
  have hT := generic_component ht
  have h := Hironaka.isClopen_irreducibleComponent_of_smooth _ (show Smooth (g ≫ₛ π) from
    inferInstance) hT
  let O : W.Opens := ⟨closure {t},h.isOpen⟩
  have : IsClosedImmersion O.ι :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [O.range_ι]; exact h.isClosed)
  have : IrreducibleSpace O.toScheme := Subtype.irreducibleSpace hT.1
  have := Hironaka.isReduced_of_smooth (O.ι ≫ₛ g ≫ₛ π)
  have := isIntegral_of_irreducibleSpace_of_isReduced O.toScheme
  let B : Source π := {
    Y := O.toScheme
    f := O.ι ≫ₛ g
    smooth := by rw [Category.assoc]; infer_instance
    compact := by rw [Category.assoc]; infer_instance
    qp := by
      obtain ⟨n,j,hj,e⟩ := Family.qp_field outer A.qp
      exact ⟨n,O.ι ≫ₛ j,inferInstance,by rw [Category.assoc,e,Category.assoc]⟩ }
  have ev : O.ι (genericPoint B.Y) = t := by
    apply ht.2 _ trivial
    let z : O.toScheme := ⟨t,subset_closure (Set.mem_singleton _)⟩
    exact (genericPoint_specializes z).map O.ι.continuous
  have ex : maximalIn Set.univ (genericPoint V) := ⟨trivial,fun w _ b =>
    (Specializes.antisymm b (genericPoint_specializes _)).eq⟩
  refine ⟨B,O.ι,inferInstance,inferInstance,rfl,ev,?_⟩
  unfold H4.LM.Corrected.codim Source.dim
  rw [component_height pb _ ex,← closed_height O.ι,ev,component_height outer _ ht]

theorem component_point (C : irreducibleComponents W) :
    ∃ t : W, maximalIn Set.univ t ∧ closure {t} = C.val := by
  obtain ⟨t,h⟩ := QuasiSober.sober C.property.1 (isClosed_of_mem_irreducibleComponents _ C.property)
  refine ⟨t,⟨trivial,fun w _ b => ?_⟩,h.def⟩
  have sub := C.property.2 isIrreducible_singleton.closure
    (show C.val ⊆ closure {w} by
      rw [← h.def]; exact closure_minimal (Set.singleton_subset_iff.mpr b.mem_closure) isClosed_closure)
  exact (Specializes.antisymm b (h.specializes (sub (subset_closure (Set.mem_singleton _))))).eq

include pb sq in
theorem indexed_source (C : irreducibleComponents W) :
    ∃ (B : Source π) (i : B.Y ⟶ W), IsOpenImmersion i ∧ IsClosedImmersion i ∧
      i ≫ₛ g = B.f ∧ Set.range i = C.val ∧ codim B = codim A := by
  obtain ⟨t,ht,htc⟩ := component_point C
  obtain ⟨B,i,ho,hc,he,hg,hd⟩ := source_component pb A sq t ht
  have h := ((genericPoint_spec B.Y).image i.continuous).def
  rw [Set.image_univ,i.isClosedMap.isClosed_range.closure_eq,hg,htc] at h
  exact ⟨B,i,ho,hc,he,h.symm,hd⟩

#print axioms indexed_source
#print axioms source_component
end H4.Work.T10
end
