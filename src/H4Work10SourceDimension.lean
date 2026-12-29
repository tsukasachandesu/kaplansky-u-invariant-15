import H4Work10DegreePush
import H4CommonComponents

/-! # 体拡大した滑らかな源の各既約成分での次元 -/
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

open H4.Generic.IncidenceChart H4.CommonField Topology
open H4.LM (Z)
variable {X W : Scheme.{0}} {K L : Type} [Field K] [Field L]
    {q : X ⟶ Spec (.of K)} {π : W ⟶ Spec (.of L)} {p : W ⟶ X} {u : K →+* L}

/-- 整射では点の特殊化の鎖を両方向に移す。 -/
theorem integral_height (j : W ⟶ X) [IsIntegralHom j] (x : W) :
    Order.height (j x) = Order.height x := by
  have := integral_fiber j
  have mono : StrictMono j := by
    intro a b ab
    exact ⟨ab.le.map j.continuous,fun e => ab.ne
      (H4.Etale.single_specialization j ab.le (Specializes.antisymm
        (ab.le.map j.continuous) e).eq).symm⟩
  exact (Order.height_eq_of_strictMono j mono (fun _ _ h => by
    obtain ⟨y,b,e⟩ := j.isClosedMap.specializingMap h.le
    exact ⟨y,⟨b,fun bad => h.not_ge (e ▸ (Specializes.map bad j.continuous))⟩,e⟩) x).symm

theorem closed_height_zero (x : X) (h : IsClosed ({x} : Set X)) : Order.height x = 0 := by
  have := isClosed_singleton_iff_isClosedImmersion.mp h
  let t := genericPoint (Spec (X.residueField x))
  rw [← X.fromSpecResidueField_apply x t,closed_height]
  exact Order.height_eq_zero.mpr (fun _ _ => le_of_eq (Subsingleton.elim _ _))

variable [IsIntegral X] [LocallyOfFiniteType q] [QuasiCompact q]
    [LocallyOfFiniteType π] (pb : IsPullback p π q (Spec.map (CommRingCat.ofHom u)))
include pb

theorem regular_dimension [IsIntegral W] [GeometricallyIntegral p] :
    Order.height (genericPoint W) = Order.height (genericPoint X) := by
  have := QuasiCompact.compactSpace_of_compactSpace q
  obtain ⟨x,_,hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α:=X))
  let a := X.fromSpecResidueField x
  have : IsClosedImmersion a := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsFinite (a ≫ₛ q) := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have small : IsPullback (p.fiberι x) (p.fiberToSpecResidueField x) p a := .of_hasPullback _ _
  have : IsClosedImmersion (p.fiberι x) := MorphismProperty.of_isPullback small.flip inferInstance
  have : IsFinite (p.fiberι x ≫ₛ π) :=
    MorphismProperty.of_isPullback (small.flip.paste_vert pb) inferInstance
  let t := Flag.liftPoint p x
  have hy : IsClosed ({t} : Set W) := by
    have : T1Space (p.fiber x) := by
      have : IsIntegralHom (p.fiberι x ≫ₛ π) := inferInstance
      have := integral_fiber (p.fiberι x ≫ₛ π)
      apply t1Space_iff_specializes_imp_eq.mpr
      intro y z h
      exact H4.Etale.single_specialization (p.fiberι x ≫ₛ π) h (Subsingleton.elim _ _)
    simpa only [Set.image_singleton,t,Flag.liftPoint] using
      (p.fiberι x).isClosedMap {genericPoint (p.fiber x)} isClosed_singleton
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : Flat p := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field u).1.2
  have ht : fiberGeneric p t := by
    intro v h e
    exact (Specializes.antisymm h ((Flag.le_lift p v x).mpr
      (by rw [e,Flag.projection]))).eq
  rw [← Low.height_add π t,← Low.height_add q x,closed_height_zero _ hy,
    closed_height_zero _ hx,coheight_generic p t ht,Flag.projection]

omit [LocallyOfFiniteType π] in
theorem dimension_of_tower {T : Type} [Field T] (a : K →+* T) (b : T →+* L)
    (e : b.comp a = u) (reg : GeometricallyIntegral (Spec.map (CommRingCat.ofHom a)))
    (alg : b.IsIntegral) (t : W) (ht : fiberGeneric p t) (eq : p t = genericPoint X) :
    Order.height t = Order.height (genericPoint X) := by
  let A := Spec.map (CommRingCat.ofHom a)
  let B := Spec.map (CommRingCat.ofHom b)
  have ba : B ≫ₛ A = Spec.map (CommRingCat.ofHom u) := by
    unfold B A
    rw [← Spec.map_comp,← e]
    rfl
  let i := pullback.fst q A
  let s := pullback.snd q A
  have right : IsPullback i s q A := IsPullback.of_hasPullback q A
  let j : W ⟶ pullback q A := pullback.lift p (π ≫ₛ B) (by rw [Category.assoc,ba]; exact pb.w)
  have ji : j ≫ₛ i = p := pullback.lift_fst _ _ _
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
  have : IsIntegralHom j := MorphismProperty.of_isPullback left.flip
    (IsIntegralHom.SpecMap_iff.mpr alg)
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian i
  rw [← ji,fiberGeneric_comp] at ht
  rw [← ji,Scheme.Hom.comp_apply] at eq
  have := H4.LM.flatDominant i
  have e' : genericPoint ↥(pullback q A : Scheme.{0}) = j t :=
    ht.2 _ (genericPoint_specializes _) ((H4.Generic.generic_image i).trans eq.symm)
  rw [← integral_height j,← e']
  exact regular_dimension right

omit [LocallyOfFiniteType π] in
theorem field_dimension (t : W) (ht : fiberGeneric p t) (eq : p t = genericPoint X) :
    Order.height t = Order.height (genericPoint X) := by
  let := u.toAlgebra
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' K L
  let T := IntermediateField.adjoin K (Set.range x)
  have : Algebra.IsAlgebraic T L := hx.isAlgebraic_field
  refine dimension_of_tower pb (algebraMap K T) (algebraMap T L)
    (IsScalarTower.algebraMap_eq K T L).symm ?_ (algebraMap_isIntegral_iff.mpr inferInstance) t ht eq
  apply Kap15.H4Coordinates.spec_geometricallyIntegral
  intro E _ _
  have := Family.rational_tensor K E ι
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[K] E)
    hx.1.aevalEquivField).toRingEquiv.isDomain_iff.mp inferInstance

#print axioms field_dimension
end H4.Work.T10
end
