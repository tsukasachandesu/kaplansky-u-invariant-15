import H4LM
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# 特異点解消の比較定理への接続

AxiomMath/Stacks, StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericPoint.lean
の isIso_residueFieldMap_of_isIso_stalkMap を参考に、Lean 4.33.1 で
開集合上の同型から閉部分多様体への合成までを扱う。
openOfPartialIso は AxiomMath/MMP の SmoothProjectiveOpenModel.lean
（53e5ba1、Apache-2.0、LICENSE-Apache-2.0）を H4 向けに改変した。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
namespace H4.LM

variable {X Y T : Scheme.{0}} {k : Type} [Field k]

/-- AxiomMath/MMP の exists_isOpenImmersion_of_isBirationalMorphism を移植。
有理写像の等式から両者が一致する開集合を取り出す。 -/
theorem openOfPartialIso [IsIntegral Y] (π : Y ⟶ T)
    (e : Y.PartialIso T) (he : e.toRationalMap = π.toPartialMap.toRationalMap) :
    ∃ W : Y.Opens, Nonempty W ∧ IsOpenImmersion (W.ι ≫ π) := by
  obtain ⟨W, hW, h₁, h₂, h⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp he
  have hi : IsOpenImmersion e.toPartialMap.hom := by
    change IsOpenImmersion (e.iso.hom ≫ e.target.ι)
    infer_instance
  have eq : W.ι ≫ π = Y.homOfLE h₁ ≫ e.toPartialMap.hom := by
    simp only [Scheme.PartialMap.restrict_hom] at h
    rw [h]
    change W.ι ≫ π = (Y.homOfLE (le_top : W ≤ ⊤) ≫ Y.topIso.hom) ≫ π
    rw [Scheme.topIso_hom, Scheme.homOfLE_ι]
  refine ⟨W, hW.nonempty.to_subtype, ?_⟩
  rw [eq]
  infer_instance

/-- 局所環の全射から剰余体の全単射を得る。 -/
theorem residueBijectiveOfStalkSurjective (f : Y ⟶ X) (y : Y)
    (hf : Function.Surjective (f.stalkMap y).hom) :
    Function.Bijective (f.residueFieldMap y).hom := by
  refine ⟨(f.residueFieldMap y).hom.injective, ?_⟩
  intro z
  obtain ⟨w, rfl⟩ := Y.residue_surjective y z
  obtain ⟨v, rfl⟩ := hf w
  exact ⟨X.residue _ v, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.residue_residueFieldMap f y)) v⟩

set_option backward.isDefEq.respectTransparency false in
/-- 解消が一般点を含む開集合上で同型なら、閉包への射も含めて
一般点の像と剰余体の全単射を計算できる。 -/
theorem genericOfOpenImmersion [IsIntegral Y] [IsIntegral T] (π : Y ⟶ T)
    (i : T ⟶ X) [IsClosedImmersion i] (W : Y.Opens) [Nonempty W]
    [IsOpenImmersion (W.ι ≫ π)] :
    (π ≫ i) (genericPoint Y) = i (genericPoint T) ∧
    Function.Bijective ((π ≫ i).residueFieldMap (genericPoint Y)).hom := by
  have he := genericPoint_eq_of_isOpenImmersion (W.ι ≫ π)
  rw [Scheme.Hom.comp_apply, genericPoint_eq_of_isOpenImmersion W.ι] at he
  refine ⟨congrArg i he, ?_⟩
  have hπ : IsIso (π.stalkMap (W.ι (genericPoint W))) := by
    have : IsIso (π.stalkMap (W.ι (genericPoint W)) ≫ W.ι.stalkMap (genericPoint W)) := by
      rw [← Scheme.Hom.stalkMap_comp]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (W.ι.stalkMap (genericPoint W))
  rw [genericPoint_eq_of_isOpenImmersion W.ι] at hπ
  have hκ : Function.Bijective (π.residueFieldMap (genericPoint Y)).hom :=
    (IsLocalRing.ResidueField.mapEquiv
      (asIso (π.stalkMap (genericPoint Y))).commRingCatIsoToRingEquiv).bijective
  rw [Scheme.residueFieldMap_comp]
  exact hκ.comp (residueBijectiveOfStalkSurjective i _ (i.stalkMap_surjective _))

/-- 点の閉包に被約閉部分スキーム構造を入れ、元の点を一般点として得る。 -/
theorem existsIntegralClosure (x : X) :
    ∃ (T : Scheme.{0}) (i : T ⟶ X) (_ : IsIntegral T), IsClosedImmersion i ∧
      i (genericPoint T) = x := by
  let Z := Closeds.closure {x}
  let I := vanishingIdeal (X := X) Z
  let i := I.subschemeι
  have hr : Set.range i = closure {x} := by
    rw [show i = I.subschemeι from rfl, range_subschemeι]
    rfl
  have hx : x ∈ Set.range i := hr.symm ▸ subset_closure (Set.mem_singleton x)
  obtain ⟨y, hy⟩ := hx
  have hg : IsGenericPoint y Set.univ := by
    apply isGenericPoint_iff_specializes.mpr
    intro z
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    apply i.isEmbedding.toIsInducing.specializes_iff.mp
    rw [hy, specializes_iff_mem_closure, ← hr]
    exact Set.mem_range_self z
  have red : AlgebraicGeometry.IsReduced I.subscheme := by
    apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr
    intro U
    change X.affineOpens at U
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(X,U) ⧸ I.ideal U)))
    apply (affine_isReduced_iff _).mpr
    exact (Ideal.isRadical_iff_quotient_reduced (I.ideal U)).mp
      (PrimeSpectrum.isRadical_vanishingIdeal (U.2.fromSpec ⁻¹' Z))
  have hI : IsIntegral I.subscheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨(irreducibleSpace_def _).mpr hg.isIrreducible, red⟩
  exact ⟨_, i, hI, inferInstance, (congrArg i ((genericPoint_spec I.subscheme).eq hg)).trans hy⟩

/-- TauCeti の height_apply_of_isOpenImmersion のうち、滑らかな整スキームの
一般点に必要な場合に限って使う。 -/
def OpenHeight (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ (a : Source p) (W : a.Y.Opens) [Nonempty W],
    Order.height (genericPoint a.Y) = Order.height (genericPoint W)

variable (p : X ⟶ Spec (CommRingCat.of k))

/-- 一般の分離有限型スキームでは、準射影モデルを経由するために
同型となる開集合を滑らかな軌跡より小さく取れるようにしておく。 -/
def SmoothModels : Prop :=
  ∀ (T : Scheme.{0}) (i : T ⟶ X) [IsIntegral T] [IsClosedImmersion i],
    ∃ (Y : Scheme.{0}) (π : Y ⟶ T) (W : Y.Opens), IsIntegral Y ∧ Smooth (π ≫ i ≫ p) ∧
      IsProper π ∧ Nonempty W ∧ IsOpenImmersion (W.ι ≫ π) ∧ QuasiProjective (π ≫ i ≫ p)

/-- Hironaka の smoothLocus 版を適用でき、整性と準射影性も得た場合の入口。 -/
theorem smoothModelsOfSmoothLocus [CharZero k] [LocallyOfFiniteType p]
    (resolve : ∀ (T : Scheme.{0}) (i : T ⟶ X) [IsIntegral T] [IsClosedImmersion i],
      ∃ (Y : Scheme.{0}) (π : Y ⟶ T), IsIntegral Y ∧ Smooth (π ≫ i ≫ p) ∧
        IsProper π ∧ IsIso (π ∣_ (i ≫ p).smoothLocus) ∧ QuasiProjective (π ≫ i ≫ p)) :
    SmoothModels p := by
  intro T i _ _
  obtain ⟨Y, π, hY, hs, hp, he, hq⟩ := resolve T i
  let U := (i ≫ p).smoothLocus
  have hu : genericPoint T ∈ U := (i ≫ p).genericPoint_mem_smoothLocus_of_perfectField
  have : IsIso (π ∣_ U) := he
  let W := π ⁻¹ᵁ U
  have : Nonempty W := ⟨inv (π ∣_ U) (⟨genericPoint T, hu⟩ : U)⟩
  have e : W.ι ≫ π = (π ∣_ U) ≫ U.ι := (morphismRestrict_ι π U).symm
  have : IsOpenImmersion (W.ι ≫ π) := by rw [e]; infer_instance
  exact ⟨Y, π, W, hY, hs, hp, inferInstance, inferInstance, hq⟩

/-- MMP の射影多様体の開集合からの固有双有理射を使う入口。
射影空間を H4 のものに同定した後、開部分への制限を処理する。 -/
theorem smoothModelsOfProjectiveOpen
    (resolve : ∀ (T : Scheme.{0}) (i : T ⟶ X) [IsIntegral T] [IsClosedImmersion i],
      ∃ (P : Scheme.{0}) (q : P ⟶ Spec (CommRingCat.of k)) (V : P.Opens) (π : V.toScheme ⟶ T),
        IsIntegral P ∧ Smooth q ∧ QuasiProjective q ∧ Nonempty V ∧ IsProper π ∧
        π ≫ i ≫ p = V.ι ≫ q ∧
        ∃ e : V.toScheme.PartialIso T, e.toRationalMap = π.toPartialMap.toRationalMap) :
    SmoothModels p := by
  intro T i _ _
  obtain ⟨P, q, V, π, hP, hs, ⟨n, j, hj, hjq⟩, hV, hp, hh, e, he⟩ := resolve T i
  obtain ⟨W, hw, hi⟩ := openOfPartialIso π e he
  refine ⟨V.toScheme, π, W, inferInstance, ?_, hp, hw, hi, n, V.ι ≫ j, inferInstance, ?_⟩
  · rw [hh]; infer_instance
  · rw [Category.assoc, hjq, hh]

set_option backward.isDefEq.respectTransparency false in
/-- 一般点の高さの上界は開集合上の埋め込み、下界は固有性から得る。 -/
theorem existsResolutionModel [QuasiCompact p]
    (resolve : SmoothModels p) (height : OpenHeight p) (x : X) :
    ∃ a : Source p, a.image = x ∧
      Order.height (genericPoint a.Y) = Order.height a.image ∧
      Function.Bijective (a.f.residueFieldMap (genericPoint a.Y)).hom := by
  obtain ⟨T, i, hT, hi, hx⟩ := existsIntegralClosure x
  obtain ⟨Y, π, W, hY, hs, hp, hw, he, hq⟩ := resolve T i
  obtain ⟨hgen, hbij⟩ := genericOfOpenImmersion π i W
  let a : Source p := {
    Y := Y, f := π ≫ i
    smooth := by rw [Category.assoc]; exact hs
    qp := by rw [Category.assoc]; exact hq }
  refine ⟨a, hgen.trans hx, le_antisymm ?_ a.height_image_le, hbij⟩
  let j := (W.ι ≫ π) ≫ i
  have hmono : StrictMono j := by
    intro z w h
    have hj := j.isEmbedding.toIsInducing
    exact (and_congr hj.specializes_iff (not_congr hj.specializes_iff)).mpr h
  have h := Order.height_le_height_apply_of_strictMono j hmono (genericPoint W)
  have hj : j (genericPoint W) = a.image := by
    change (π ≫ i) (W.ι (genericPoint W)) = (π ≫ i) (genericPoint Y)
    rw [genericPoint_eq_of_isOpenImmersion W.ι]
  rw [hj] at h
  exact (height a W).le.trans h

/-- 外部の解消定理と開集合上の次元公式から H4 の比較用モデルを作る。 -/
def resolutionOfSmoothModels [QuasiCompact p]
    (resolve : SmoothModels p) (height : OpenHeight p) : Resolution p := by
  choose a h using existsResolutionModel p resolve height
  exact ⟨a, fun x => (h x).1, fun x => (h x).2.1, fun x => (h x).2.2⟩

#print axioms genericOfOpenImmersion
#print axioms smoothModelsOfProjectiveOpen
#print axioms existsIntegralClosure
#print axioms smoothModelsOfSmoothLocus
#print axioms resolutionOfSmoothModels

end H4.LM
end
