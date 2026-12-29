import H4GenericDimension
import H4FlagDescent
import H4QuadraticLift
import Mathlib.LinearAlgebra.Dimension.Localization

/-! # 整な体のテンソル積の一般点における剰余次数 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles
open scoped nonZeroDivisors TensorProduct
namespace H4.Work.T05.Degree
open Kap15.H4Coordinates.Cuts.Pencil
local infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem generic_degree (K A : Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A] :
    residueDegree (Spec.map (CommRingCat.ofHom (algebraMap K A))) (genericPoint _) =
      Module.finrank K A := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
  have : IsPreimmersion j := IsPreimmersion.of_isLocalization A⁰
  have : Flat j := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (FractionRing A) A⁰))
  have := H4.LM.flatDominant j
  let p := Spec.map (CommRingCat.ofHom (algebraMap K A))
  have h : j ≫ₘ p = Spec.map (CommRingCat.ofHom (algebraMap K (FractionRing A))) := by
    unfold j p
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,← IsScalarTower.algebraMap_eq]
  have e := residueDegree_comp j p (genericPoint _)
  rw [h,residue_degree_spec,degree_algebra,residueDegree_one j,H4.Generic.generic_image,mul_one] at e
  exact e.symm.trans (IsFractionRing.finrank_left_eq K A (FractionRing A)).symm

variable {K E L : Type} [Field K] [Field E] [Field L] {T : Scheme.{0}} [IsIntegral T]
  {a : T ⟶ Spec (.of E)} {b : T ⟶ Spec (.of L)}

/-- 有限拡大では次数を保つ。超越的なときは両辺の finrank が 0 になる。 -/
theorem tensor_degree [Algebra K E] [Algebra K L]
    (sq : IsPullback a b (Spec.map (CommRingCat.ofHom (algebraMap K E)))
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    residueDegree a (genericPoint T) = Module.finrank K L := by
  let c := Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[K] L)))
  let d := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight.toRingHom : L →+* E ⊗[K] L))
  have h : IsPullback c d (Spec.map (CommRingCat.ofHom (algebraMap K E)))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K E L)
  let e := sq.isoIsPullback _ _ h
  have eq : e.hom ≫ₘ c = a := sq.isoIsPullback_hom_fst _ _ h
  have : IsIntegral (Spec (.of (E ⊗[K] L))) := IsIntegral.of_isIso e.hom
  have : IsDomain (E ⊗[K] L) := (affine_isIntegral_iff (.of (E ⊗[K] L))).mp inferInstance
  rw [← eq,residueDegree_comp,residueDegree_one e.hom,H4.Generic.generic_image,mul_one]
  exact (generic_degree E (E ⊗[K] L)).trans (Module.finrank_baseChange ..)

theorem field_square {p : Spec (.of E) ⟶ Spec (.of K)} {q : Spec (.of L) ⟶ Spec (.of K)}
    (sq : IsPullback a b p q) (t : Spec (.of L)) :
    residueDegree a (genericPoint T) = residueDegree q t := by
  let := (Spec.preimage p).hom.toAlgebra
  let := (Spec.preimage q).hom.toAlgebra
  have hp : Spec.map (CommRingCat.ofHom (algebraMap K E)) = p := Spec.map_preimage p
  have hq : Spec.map (CommRingCat.ofHom (algebraMap K L)) = q := Spec.map_preimage q
  rw [← hq,residue_degree_spec,degree_algebra]
  exact tensor_degree (K:=K) (by rw [hp,hq]; exact sq)

#print axioms field_square

section
open H4.Generic
variable {X Y : Scheme.{0}} [IsIntegral Y]

/-- 関数体への制限にも使える平坦な前埋め込み。 -/
theorem integral_slice (j : X ⟶ Y) [Flat j] [IsPreimmersion j] [Nonempty X] : IsIntegral X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    have := stalkIso j x
    exact isReduced_of_injective (inv (j.stalkMap x)).hom
      (ConcreteCategory.bijective_of_isIso _).1
  have := isReduced_of_isReduced_stalk X
  obtain ⟨x,_,hx⟩ := Flat.generalizingMap j
    (genericPoint_specializes (j (Classical.arbitrary X)))
  have h : IsGenericPoint x Set.univ := by
    apply isGenericPoint_iff_specializes.mpr
    intro y
    refine iff_of_true ?_ trivial
    apply j.isEmbedding.toIsInducing.specializes_iff.mp
    rw [hx]
    exact genericPoint_specializes _
  have := (irreducibleSpace_def X).mpr h.isIrreducible
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- 体拡大による基底変換が整なら、元の基底の関数体に制限して次数を読む。 -/
theorem fiber_degree [IsIntegral X] {g : X ⟶ Y} {u : X ⟶ Spec (.of L)}
    {s : Y ⟶ Spec (.of K)} {q : Spec (.of L) ⟶ Spec (.of K)}
    (sq : IsPullback g u s q) (l : Spec (.of L)) :
    residueDegree g (genericPoint X) = residueDegree q l := by
  have : Surjective q := ⟨fun y => ⟨l,Subsingleton.elim _ _⟩⟩
  have : Flat (eta Y) := flatStalk _ _
  let j := pullback.snd (eta Y) g
  let a := pullback.fst (eta Y) g
  have : Surjective g := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Nonempty ↥(pullback (eta Y) g : Scheme.{0}) :=
    ⟨(a.surjective (genericPoint _)).choose⟩
  have := integral_slice j
  have := H4.LM.flatDominant j
  have sq' : IsPullback a j (eta Y) g := .of_hasPullback _ _
  have h := field_square (E:=Y.functionField) (sq'.paste_vert sq) l
  have e := congrArg (fun b => residueDegree b (genericPoint _)) sq'.w
  rw [residueDegree_comp,residueDegree_comp,residueDegree_one (eta Y),
    residueDegree_one j,generic_image,one_mul,mul_one] at e
  exact e.symm.trans h
end

#print axioms fiber_degree

section
open H4.Generic.Cycles.Flag
variable {U X V Y : Scheme.{0}} {r : U ⟶ X} {g : U ⟶ V} {p : X ⟶ Y} {d : V ⟶ Y}

/-- 幾何的整なファイバーの一般点どうしで、順像の点と整数係数がともに一致する。 -/
theorem degree_lift [GeometricallyIntegral r] [GeometricallyIntegral d]
    (sq : IsPullback r g p d) (x : X) :
    g (liftPoint r x) = liftPoint d (p x) ∧
    residueDegree g (liftPoint r x) = residueDegree p x := by
  let k := Spec.map (p.residueFieldMap x)
  let l := genericPoint (Spec (X.residueField x))
  have pb := isPullback_fiberToSpecResidueField_of_isPullback sq.flip x
  let f : r.fiber x ⟶ d.fiber (p x) :=
    pullback.map _ _ _ _ g k p sq.w (by simp [k])
  have h : IsPullback f (r.fiberToSpecResidueField x) (d.fiberToSpecResidueField (p x)) k := pb
  have : Flat f := MorphismProperty.of_isPullback h.flip inferInstance
  have := H4.LM.flatDominant f
  have e : f ≫ₘ d.fiberι (p x) = r.fiberι x ≫ₘ g := pullback.lift_fst ..
  constructor
  · unfold liftPoint
    rw [← Scheme.Hom.comp_apply,← e,Scheme.Hom.comp_apply,H4.Generic.generic_image]
  · have eq := congrArg (fun m => residueDegree m (genericPoint _)) e
    rw [residueDegree_comp,residueDegree_comp,residueDegree_one (d.fiberι (p x)),
      residueDegree_one (r.fiberι x),one_mul,mul_one] at eq
    exact eq.symm.trans ((fiber_degree (K:=Y.residueField (p x)) (L:=X.residueField x) h l).trans
      (residue_degree_spec (p.residueFieldMap x).hom l))
end

#print axioms degree_lift
end H4.Work.T05.Degree
end
