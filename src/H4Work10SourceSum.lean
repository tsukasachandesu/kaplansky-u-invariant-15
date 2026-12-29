import H4Work10SourceComponents
import H4Work06ToddAction

/-! # 滑らかな源が分裂するときの三成分の順像 -/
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

open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Generic.IncidenceChart H4.Work.T06

variable {W X V : Scheme.{0}} {K L : Type} [Field K] [Field L]
    {q : X ⟶ Spec (.of K)} {π : V ⟶ Spec (.of L)} {d : V ⟶ X} {u : K →+* L}

theorem open_pull [AlgebraicGeometry.IsNoetherian W] [AlgebraicGeometry.IsNoetherian V]
    (i : V ⟶ W) [IsOpenImmersion i] (z : Z W) : Low.onOpen i z = pullCycle i z := by
  ext x
  rw [pull_value,if_pos (show fiberGeneric i x from fun _ _ e => i.isEmbedding.injective e)]
  rfl

section
variable [Fintype (irreducibleComponents W)]
    (B : irreducibleComponents W → Source π)
    (i : ∀ c, (B c).Y ⟶ W) [∀ c, IsOpenImmersion (i c)]
    (g : W ⟶ V) [Smooth (g ≫ₛ π)]
    (eq : ∀ c, i c ≫ₛ g = (B c).f) (ranges : ∀ c, Set.range (i c) = c.val)

include eq ranges in
theorem push_pieces (z : Z W) :
    pushCycle g z = ∑ c, pushCycle (B c).f (Low.onOpen (i c) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add,ha,hb,Finset.sum_add_distrib]
  | single x n =>
    let c : irreducibleComponents W :=
      ⟨irreducibleComponent x,irreducibleComponent_mem_irreducibleComponents x⟩
    have hx : x ∈ c.val := mem_irreducibleComponent
    rw [Finset.sum_eq_single c]
    · obtain ⟨y,h⟩ : x ∈ Set.range (i c) := (ranges c).symm ▸ hx
      rw [← h,Low.onOpen_single,pushCycle_single,pushCycle_single,← eq,
        H4.Generic.Cycles.residueDegree_comp,H4.Generic.Cycles.residueDegree_one (i c),mul_one,Scheme.Hom.comp_apply]
    · intro j _ ne
      have hn : x ∉ Set.range (i j) := by
        rw [ranges]
        exact fun h => Set.disjoint_left.mp
          (Hironaka.smoothComponentsDisjoint L W (g ≫ₛ π) inferInstance _ j.property _ c.property
            (fun e => ne (Subtype.ext e))) h hx
      rw [Low.onOpen_outside _ hn,map_zero]
    · simp
end

theorem open_unit [AlgebraicGeometry.IsNoetherian W] [AlgebraicGeometry.IsNoetherian V] [IsIntegral X] [IsIntegral V]
    (r : W ⟶ X) [Flat r] (i : V ⟶ W) [IsOpenImmersion i] (m : ℤ)
    (hr : OnPrincipal r m) : Low.openChow i m (onChow r m hr (prime m (genericPoint X))) =
      prime m (genericPoint V) := by
  let f := i ≫ₛ r
  have ge : IsGenericPoint (genericPoint V) (f ⁻¹' closure {genericPoint X}) := by
    rw [(genericPoint_spec X).def,Set.preimage_univ]
    exact genericPoint_spec V
  change cl m (Low.onOpen i (pullCycle r (Finsupp.single (genericPoint X) 1))) = _
  rw [open_pull, pull_comp,pull_single,Flag.components_of_generic ge,one_zsmul]; rfl

section
variable [IsIntegral X] [IsIntegral V] [LocallyOfFiniteType q] [QuasiCompact q]
    [AlgebraicGeometry.IsNoetherian V] [AlgebraicGeometry.IsNoetherian W] [CharZero K]
    [LocallyOfFiniteType π]
    (pb : IsPullback d π q (Spec.map (CommRingCat.ofHom u)))
    (A : Source q) {g : W ⟶ V} {r : W ⟶ A.Y} (sq : IsPullback r g A.f d)
    [Fintype (irreducibleComponents W)]
    (B : irreducibleComponents W → Source π)
    (i : ∀ c, (B c).Y ⟶ W) [∀ c, IsOpenImmersion (i c)]
    (eq : ∀ c, i c ≫ₛ g = (B c).f) (ranges : ∀ c, Set.range (i c) = c.val)
include pb sq eq ranges

omit [IsIntegral X] [IsIntegral V] [LocallyOfFiniteType π] in
theorem chow_pieces (D : ChernData q) (E : ChernData π)
    (hd : OnPrincipal d 8) (hr : OnPrincipal r 8) (x : CH A.Y 8) :
    onChow d 8 hd (properPush A.f (D.descend A) 8 x) =
      ∑ c, properPush (B c).f (E.descend (B c)) 8
        (Low.openChow (i c) 8 (onChow r 8 hr x)) := by
  have : Smooth (g ≫ₛ π) := MorphismProperty.of_isPullback (sq.paste_vert pb) inferInstance
  obtain ⟨z,rfl⟩ := cl_surj 8 x
  have e := congrArg (cl 8) ((Family.field_push pb sq z).trans
    (push_pieces B i g eq ranges (pullCycle r z)))
  rw [map_sum] at e
  exact e

theorem gen_pieces (D : ChernData q) (E : ChernData π)
    (hd : OnPrincipal d 8) (hr : OnPrincipal r 8)
    (cap : ∀ c n z, Low.openChow (i c) 8 (onChow r 8 hr (D.cap A n z)) =
      E.cap (B c) n (Low.openChow (i c) 8 (onChow r 8 hr z))) :
    restrictAll (onChow d 8 hd) ((corrected D.terms).gen A) =
      ∑ c, (corrected E.terms).gen (B c) := by
  have : CharZero L := charZero_of_injective_ringHom u.injective
  have : Flat d := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field u).1.2
  have : Flat r := MorphismProperty.of_isPullback sq.flip inferInstance
  let R := fun c => (Low.openChow (i c) 8).comp (onChow r 8 hr)
  have em (c) : lift (R c) (fundamental D A) = fundamental E (B c) := by
    let x := prime 8 (genericPoint A.Y)
    have e := Todd.commute (R c) (D.cap A) (E.cap (B c)) (cap c) x
    have := source_noetherian π (B c)
    have top : R c x = prime 8 (genericPoint (B c).Y) := open_unit r (i c) 8 hr
    change (R c x,R c (Todd.t (D.cap A) x),R c (Todd.t2 (D.cap A) x)) = _
    rw [e.1,e.2,top]; rfl
  have e (z : Carrier A.Y) :
      restrictAll (onChow d 8 hd) (send D A z) =
        ∑ c, send E (B c) (lift (R c) z) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_sum,Prod.snd_sum]
    · exact chow_pieces pb A sq B i eq ranges D E hd hr z.1
    · exact chow_pieces pb A sq B i eq ranges D E hd hr z.2.1
    · exact chow_pieces pb A sq B i eq ranges D E hd hr z.2.2
  rw [← basic,e]
  simp only [em]
  exact Finset.sum_congr rfl fun c _ => basic E (B c)

#print axioms gen_pieces
end

section
variable [IsIntegral X] [IsIntegral V] [LocallyOfFiniteType q] [QuasiCompact q]
    [AlgebraicGeometry.IsNoetherian V] [AlgebraicGeometry.IsNoetherian W] [CharZero K]
    [LocallyOfFiniteType π]
    (pb : IsPullback d π q (Spec.map (CommRingCat.ofHom u)))
    (A : Source q) {g : W ⟶ V} {r : W ⟶ A.Y} (sq : IsPullback r g A.f d)
include pb sq

theorem source_mem (D : ChernData q) (E : ChernData π)
    (hd : OnPrincipal d 8) (hr : OnPrincipal r 8)
    (cap : ∀ (B : Source π) (i : B.Y ⟶ W) [IsOpenImmersion i] [IsClosedImmersion i],
      i ≫ₛ g = B.f → ∀ n z, Low.openChow i 8 (onChow r 8 hr (D.cap A n z)) =
        E.cap B n (Low.openChow i 8 (onChow r 8 hr z))) :
    restrictAll (onChow d 8 hd) ((corrected D.terms).gen A) ∈
      (corrected E.terms).M (H4.LM.Corrected.codim A) := by
  let : Fintype (irreducibleComponents W) := (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α:=↥W)).fintype
  choose B i ho hc he range hdim using indexed_source pb A sq
  have hin (c) := cap (B c) (i c) (he c)
  rw [gen_pieces pb A sq B i he range D E hd hr hin]
  refine Submodule.sum_mem _ fun c _ => Submodule.subset_span ⟨B c,0,by decide,?_,rfl⟩
  simpa using hdim c

#print axioms source_mem
end
end H4.Work.T10
end
