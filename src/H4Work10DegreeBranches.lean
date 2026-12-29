import H4Work10DegreeFields

/-! # 基底を代数拡大したときの固有順像と枝の和 -/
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

open H4.Etale
variable {U X V Y : Scheme.{0}} {r : U ⟶ X} {g : U ⟶ V} {p : X ⟶ Y} {d : V ⟶ Y}
    [LocallyOfFiniteType p] [IsIntegralHom d] (sq : IsPullback r g p d)

include sq in
theorem sum_branches (x : X) [CharZero (Y.residueField (p x))] (v : V) (hv : d v = p x)
    (s : Finset U) (hs : ∀ u, u ∈ s ↔ r u = x ∧ g u = v) :
    ∑ u ∈ s, residueDegree g u = residueDegree p x := by
  let k := Spec.map (p.residueFieldMap x)
  let f : r.fiber x ⟶ d.fiber (p x) :=
    pullback.map _ _ _ _ g k p sq.w (by simp [k])
  have h : IsPullback f (r.fiberToSpecResidueField x) (d.fiberToSpecResidueField (p x)) k :=
    isPullback_fiberToSpecResidueField_of_isPullback sq.flip x
  have e : f ≫ₛ d.fiberι (p x) = r.fiberι x ≫ₛ g := pullback.lift_fst ..
  obtain ⟨t,rfl⟩ : v ∈ Set.range (d.fiberι (p x)) := by
    rw [Scheme.Hom.range_fiberι]; exact hv
  let m := (d.fiber (p x)).fromSpecResidueField t
  let j := pullback.snd m f
  let a := pullback.fst m f
  have z : IsPullback a j m f := .of_hasPullback _ _
  have outer := z.paste_vert h
  have := integral_fiber d (p x)
  have : IsClosedImmersion m := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.range_fromSpecResidueField]; exact isClosed_singleton)
  have : IsIntegralHom (d.fiberToSpecResidueField (p x)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have alg : (Spec.preimage (m ≫ₛ d.fiberToSpecResidueField (p x))).hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff,Spec.map_preimage]; infer_instance
  have ft : (Spec.preimage k).hom.EssFiniteType := by
    rw [show Spec.preimage k = p.residueFieldMap x from Spec.preimage_map _]
    exact (LocallyOfFiniteType.stalkMap p x).residueFieldMap
  have eq : (j ≫ₛ r.fiberι x) ≫ₛ g = a ≫ₛ m ≫ₛ d.fiberι (p x) := by
    rw [Category.assoc,← e,← Category.assoc,← z.w,Category.assoc]
  change _ = fieldDegree (p.residueFieldMap x).hom
  rw [← show Spec.preimage k = p.residueFieldMap x from Spec.preimage_map _]
  refine field_sum (K:=Y.residueField (p x)) outer alg ft s (residueDegree g) (j ≫ₛ r.fiberι x)
    (j ≫ₛ r.fiberι x).isEmbedding.injective ?_ ?_
  · intro u
    rw [hs]
    constructor
    · rintro ⟨hr,hg⟩
      obtain ⟨b,rfl⟩ : u ∈ Set.range (r.fiberι x) := by rw [Scheme.Hom.range_fiberι]; exact hr
      have hb : f b = t := (d.fiberι _).isEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply,e]; exact hg)
      obtain ⟨y,_,hy⟩ := Scheme.exists_preimage_of_isPullback z
        (genericPoint (Spec ((d.fiber (p x)).residueField t))) b
        (by rw [hb]; exact Scheme.fromSpecResidueField_apply ..)
      exact ⟨y,by rw [Scheme.Hom.comp_apply,hy]⟩
    · rintro ⟨y,rfl⟩
      constructor
      · exact (show _ ∈ r ⁻¹' ({x} : Set X) by
          rw [← Scheme.Hom.range_fiberι]; exact ⟨j y,rfl⟩)
      · rw [← Scheme.Hom.comp_apply,eq,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
        rw [show m _ = t from Scheme.fromSpecResidueField_apply ..]
  · intro y
    have w := congrArg (fun b => residueDegree b y) eq
    rw [residueDegree_comp,residueDegree_one (j ≫ₛ r.fiberι x),mul_one,residueDegree_comp,
      residueDegree_one (m ≫ₛ d.fiberι (p x)),one_mul] at w
    exact w

#print axioms sum_branches

variable [AlgebraicGeometry.IsNoetherian U] [AlgebraicGeometry.IsNoetherian V]
  [Flat d] {K : Type} [Field K] [CharZero K]

include sq in
theorem algebraic_push (q : Y ⟶ Spec (.of K)) (c : H4.Generic.Cycles.Cycle X) :
    pullCycle d (pushCycle p c) = pushCycle g (pullCycle r c) := by
  have : IsIntegralHom r := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Flat r := MorphismProperty.of_isPullback sq.flip inferInstance
  have := integral_fiber r
  have := integral_fiber d
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single x n =>
    have : CharZero (Y.residueField (p x)) := charZero_of_injective_ringHom
      (Spec.preimage (Y.fromSpecResidueField (p x) ≫ₛ q)).hom.injective
    have e : pullCycle r (Finsupp.single x n) = ∑ u ∈ lifts r x, Finsupp.single u n := by
      rw [pull_single]
      unfold lifts
      conv => lhs; arg 2; rw [← Finsupp.sum_single (components (r ⁻¹' closure {x}))]
      rw [Finsupp.sum,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [components_at,if_pos ((mem_lifts r _).mp hu),Finsupp.smul_single,smul_eq_mul,mul_one]
    ext v
    rw [pull_at,pushCycle_single,Finsupp.single_apply,e,map_sum,Finsupp.finsetSum_apply]
    simp only [pushCycle_single,Finsupp.single_apply]
    rw [← Finset.sum_filter,← Finset.sum_mul,← Nat.cast_sum]
    split
    · rename_i hv
      rw [sum_branches sq x v hv.symm _ (by intro u; rw [Finset.mem_filter,mem_lifts])]
    · rename_i hv
      have empty : (lifts r x).filter (fun u => g u = v) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rw [Finset.mem_filter,mem_lifts] at hu
        exact hv (by rw [← hu.1,← hu.2,← Scheme.Hom.comp_apply,sq.w]; rfl)
      rw [empty,Finset.sum_empty,Nat.cast_zero,zero_mul]

#print axioms algebraic_push
end H4.Work.T10
end
