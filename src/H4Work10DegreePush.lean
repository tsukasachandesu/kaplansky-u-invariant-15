import H4Work10DegreeBranches
import H4Work10ChernField
import H4FlagTestChow

/-! # 任意の標数零の体拡大で順像を比較する -/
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

open H4.Generic.IncidenceChart
open H4.LM (Z)
variable {U X V Y : Scheme.{0}} {r : U ⟶ X} {g : U ⟶ V} {p : X ⟶ Y} {d : V ⟶ Y}
    [AlgebraicGeometry.IsNoetherian U] [AlgebraicGeometry.IsNoetherian V]

theorem regular_push [Flat r] [Flat d] [GeometricallyIntegral r] [GeometricallyIntegral d]
    (sq : IsPullback r g p d) (c : Z X) :
    pullCycle d (pushCycle p c) = pushCycle g (pullCycle r c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single x n =>
    obtain ⟨e,h⟩ := T05.Degree.degree_lift sq x
    rw [pushCycle_single,Flag.pull_eq,Flag.pull_eq]
    change Finsupp.mapDomain _ _ = pushCycle _ (Finsupp.mapDomain _ _)
    rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single,pushCycle_single,e,h]

namespace Family
variable {K L : Type} [Field K] [Field L] [CharZero K]
    {q : Y ⟶ Spec (.of K)} [LocallyOfFiniteType q] [QuasiCompact q]
    {π : V ⟶ Spec (.of L)} {u : K →+* L} [LocallyOfFiniteType p] [QuasiCompact p]
    (pb : IsPullback d π q (Spec.map (CommRingCat.ofHom u))) (sq : IsPullback r g p d)
include pb sq

theorem push_of_tower {T : Type} [Field T] (a : K →+* T) (b : T →+* L) (e : b.comp a = u)
    (reg : GeometricallyIntegral (Spec.map (CommRingCat.ofHom a))) (alg : b.IsIntegral)
    (c : Z X) : pullCycle d (pushCycle p c) = pushCycle g (pullCycle r c) := by
  let A := Spec.map (CommRingCat.ofHom a)
  let B := Spec.map (CommRingCat.ofHom b)
  have ba : B ≫ₛ A = Spec.map (CommRingCat.ofHom u) := by
    unfold B A
    rw [← Spec.map_comp,← e]
    rfl
  let i := pullback.fst q A
  let s := pullback.snd q A
  have right : IsPullback i s q A := IsPullback.of_hasPullback q A
  let j : V ⟶ pullback q A := pullback.lift d (π ≫ₛ B) (by rw [Category.assoc,ba]; exact pb.w)
  have ji : j ≫ₛ i = d := pullback.lift_fst _ _ _
  have js : j ≫ₛ s = π ≫ₛ B := pullback.lift_snd _ _ _
  have left : IsPullback j π s B := IsPullback.of_right (by rw [ji,ba]; exact pb) js right
  have : LocallyOfFiniteType s := MorphismProperty.of_isPullback right inferInstance
  have : QuasiCompact s := MorphismProperty.of_isPullback right inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := QuasiCompact.compactSpace_of_compactSpace s
  have : AlgebraicGeometry.IsNoetherian (pullback q A) := ⟨⟩
  have : Flat i := MorphismProperty.of_isPullback right.flip (Gr.fpqc_field a).1.2
  have : GeometricallyIntegral i := MorphismProperty.of_isPullback right.flip reg
  have : Flat j := MorphismProperty.of_isPullback left.flip (Gr.fpqc_field b).1.2
  have : CharZero T := charZero_of_injective_ringHom a.injective
  have : IsIntegralHom j := MorphismProperty.of_isPullback left.flip
    (IsIntegralHom.SpecMap_iff.mpr alg)
  let l := pullback.fst p i
  let m := pullback.snd p i
  have small : IsPullback l m p i := .of_hasPullback _ _
  obtain ⟨k,kl,top⟩ : ∃ k, k ≫ₛ l = r ∧ IsPullback k g m j := by
    have outer : IsPullback r g p (j ≫ₛ i) := by rw [ji]; exact sq
    exact ⟨_,small.lift_fst _ _ _,outer.of_right' small⟩
  have : Flat k := MorphismProperty.of_isPullback top.flip inferInstance
  have : Flat l := MorphismProperty.of_isPullback small.flip inferInstance
  have : GeometricallyIntegral l := MorphismProperty.of_isPullback small.flip inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian m
  have := QuasiCompact.compactSpace_of_compactSpace m
  have : AlgebraicGeometry.IsNoetherian (pullback p i) := ⟨⟩
  rw [← ji,← kl,← pull_comp,← pull_comp,regular_push small,algebraic_push top s]

theorem field_push (c : Z X) :
    pullCycle d (pushCycle p c) = pushCycle g (pullCycle r c) := by
  let := u.toAlgebra
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' K L
  let T := IntermediateField.adjoin K (Set.range x)
  have : Algebra.IsAlgebraic T L := hx.isAlgebraic_field
  refine push_of_tower pb sq (algebraMap K T) (algebraMap T L)
    (IsScalarTower.algebraMap_eq K T L).symm ?_ (algebraMap_isIntegral_iff.mpr inferInstance) c
  apply Kap15.H4Coordinates.spec_geometricallyIntegral
  intro E _ _
  have := rational_tensor K E ι
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[K] E)
    hx.1.aevalEquivField).toRingEquiv.isDomain_iff.mp inferInstance

omit pb sq in
theorem field_degree {f : X ⟶ Spec (.of K)} {l : U ⟶ Spec (.of L)}
    [IsProper f] [IsProper l] {w : U ⟶ X}
    (cart : IsPullback w l f (Spec.map (CommRingCat.ofHom u)))
    (hf : DivisorCriterion f) (hl : DivisorCriterion l) (c : Z X) :
    cycleDegree l hl (cl 0 (pullCycle w c)) = cycleDegree f hf (cl 0 c) := by
  let a := Spec.map (CommRingCat.ofHom u)
  have bot : IsPullback a (𝟙 _) (𝟙 _) a := (IsPullback.id_horiz a).flip
  have : Flat a := (Gr.fpqc_field u).1.2
  have gen : fiberGeneric a (default : fieldSpec L) :=
    fun _ _ _ => Subsingleton.elim _ _
  change fieldSpecEquiv L (properPush l hl 0 (QuotientAddGroup.mk _)) =
    fieldSpecEquiv K (properPush f hf 0 (QuotientAddGroup.mk _))
  rw [properPush_mk,properPush_mk,fieldSpecEquiv_mk,fieldSpecEquiv_mk,
    ← field_push bot cart,pull_value,if_pos gen,Subsingleton.elim (a _) default]

#print axioms field_degree

#print axioms field_push
end Family
end H4.Work.T10
end
