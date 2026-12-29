import H4LinesBoundary
import H4QuadraticLift
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # 六列の座標が剰余体を生成することと従属境界の余次元 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open H4.Generic.Cycles.Diagonal H4.Work.T09.GrNumbers.Ordered
open Kap15.H4Coordinates.Cuts.Pencil
open scoped IntermediateField.algebraAdjoinAdjoin
variable (A : Tuple 6) (p : Pivot)

theorem eval_coord (x : U A p) (i : Fin 6) (r : Fin 15) :
    coord ((U A p).fromSpecResidueField x ≫ₘ entry A p i) r =
      (Scheme.ΓSpecIso ((U A p).residueField x)).inv (columns A p x i r) := by
  rw [coord_comp, residue_app]
  rfl

/-- 全成分が E にある点は、六つの射影を同時に E 上で構成できる。 -/
theorem descend_columns (x : U A p) [Algebra ℚ ((U A p).residueField x)]
    (E : IntermediateField ℚ ((U A p).residueField x))
    (h : ∀ i r, columns A p x i r ∈ E) :
    ∃ z : Spec (.of E) ⟶ A.Y,
      Spec.map (CommRingCat.ofHom (algebraMap E ((U A p).residueField x))) ≫ₘ z =
        (U A p).fromSpecResidueField x ≫ₘ inc A p := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap ℚ E))
  let f := Spec.map (CommRingCat.ofHom (algebraMap E ((U A p).residueField x)))
  let w (i : Fin 6) (r : Fin 15) : E := ⟨_,h i r⟩
  let u (i : Fin 6) (r : Fin 15) := Segre.read (𝟙 (Spec (.of E))) (w i r)
  have hw (i : Fin 6) : u i (p i) = 1 := by
    have he : w i (p i) = 1 := Subtype.ext (normalized A p x i)
    unfold u
    rw [he,map_one]
  let g (i : Fin 6) := make t (u i) (hw i)
  obtain ⟨z,hz⟩ := A.exists_map t (fun i => g i ≫ₘ chart ℚ (p i))
  refine ⟨z,A.unique _ _ ?_⟩
  intro i
  rw [Category.assoc,hz,Category.assoc,← entry_eq,← Category.assoc,← Category.assoc]
  apply congrArg (fun v => v ≫ₘ chart ℚ (p i))
  apply chart_ext (over_rat _ _)
  intro r
  rw [coord_comp, show g i = make t (u i) (hw i) from rfl, coord_make, eval_coord]
  change f.appTop (Segre.read (𝟙 (Spec (.of E))) (w i r)) = _
  rw [← Segre.read_comp,Category.comp_id]
  have he := Segre.read_spec (𝟙 (Spec ((U A p).residueField x)))
    (algebraMap E ((U A p).residueField x)) (w i r)
  rw [Category.id_comp] at he
  refine he.trans ?_
  rw [Segre.read,Scheme.Hom.id_appTop]
  rfl

theorem coordinate_field (x : U A p) [Algebra ℚ ((U A p).residueField x)] :
    IntermediateField.adjoin ℚ {z | ∃ i r, columns A p x i r = z} = ⊤ := by
  let E := IntermediateField.adjoin ℚ {z | ∃ i r, columns A p x i r = z}
  let f := algebraMap E ((U A p).residueField x)
  obtain ⟨z,hz⟩ := descend_columns A p x E
    (fun i r => IntermediateField.subset_adjoin ℚ _ ⟨i,r,rfl⟩)
  have : SurjectiveOnStalks (Spec.map (CommRingCat.ofHom f) ≫ₘ z) := by
    rw [hz]
    infer_instance
  have : SurjectiveOnStalks (Spec.map (CommRingCat.ofHom f)) :=
    SurjectiveOnStalks.of_comp _ z
  apply IntermediateField.finrank_eq_one_iff_eq_top.mp
  rw [← degree_algebra E ((U A p).residueField x),
    ← residue_degree_spec f (IsLocalRing.closedPoint ((U A p).residueField x)),residueDegree_one]

private theorem top_trdeg (k L : Type) [Field k] [Field L] [Algebra k L] :
    Algebra.trdeg k (⊤ : IntermediateField k L) = Algebra.trdeg k L :=
  (IntermediateField.topEquiv : (⊤ : IntermediateField k L) ≃ₐ[k] L).trdeg_eq

theorem height_bound (x : U A p) (h : inc A p x ∉ independent A) :
    Order.height (inc A p x) ≤ 74 := by
  let u := (U A p).fromSpecResidueField x ≫ₘ inc A p ≫ₘ A.p
  let := (Spec.preimage u).hom.toAlgebra
  have ht := dependent_trdeg ℚ (columns A p x) p (normalized A p x) (outside A p x h)
  rw [coordinate_field A p x, top_trdeg] at ht
  have he : (ResidueHeight.tr u).toNat ≤ 74 := by
    change (Algebra.trdeg ℚ ((U A p).residueField x)).toNat ≤ 74
    simpa using Cardinal.toNat_le_toNat ht (by simp)
  rw [ResidueHeight.tr_point A.p, ← ResidueHeight.tr_map A.p (inc A p) x
    (by rw [residueDegree_one]; decide)]
  exact_mod_cast he

theorem codimension (y : A.Y) (hy : y ∉ independent A) : 10 ≤ Order.coheight y := by
  obtain ⟨p,hp⟩ := patches A y
  have h : Order.height y ≤ 74 := height_bound A p ⟨y,hp⟩ hy
  have g : Order.height (genericPoint A.Y) = 84 := by
    have hh := A.dim
    rw [ResidueHeight.tr_point A.p, ENat.toNat_natCast] at hh
    rw [ResidueHeight.tr_point A.p,hh]
    norm_num
  have hd := Low.height_add A.p y
  rw [g] at hd
  by_contra! hn
  have e := ENat.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (by simp) h) h hn
  rw [hd] at e
  exact (by norm_num : ¬(84:ℕ∞) < 74+10) e

#check coordinate_field
#check codimension
#print axioms coordinate_field
#print axioms codimension
end H4.Stacks433.EulerGeometry.Lines
end
