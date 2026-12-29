import H4Generic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# 命題 9 C のグラフ閉包と一般ファイバー

最初の二補題は IAS 配布の Resolution の
`Desingularization/FunctorialResolution/SpecStalkMap/Flatness.lean` と
`FlatPullbacks/StalkMapsOfFlatPreimmersions.lean` から移植した。
一般点への射が開埋め込みであるとは仮定しない。
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.Generic

universe u
variable {X Y T : Scheme.{u}}

theorem flatStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let := (X.presheaf.germ U x hxU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    exact IsLocalization.flat _ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  show Flat (Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec)
  infer_instance

theorem stalkIso (j : Y ⟶ X) [Flat j] [IsPreimmersion j] (x : Y) :
    IsIso (j.stalkMap x) := by
  let := (j.stalkMap x).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (j x)) (Y.presheaf.stalk x) := Flat.stalkMap j x
  have : IsLocalHom (algebraMap (X.presheaf.stalk (j x)) (Y.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (j.stalkMap x).hom)
  have : Module.FaithfullyFlat (X.presheaf.stalk (j x)) (Y.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨FaithfulSMul.algebraMap_injective (X.presheaf.stalk (j x)) (Y.presheaf.stalk x),
      j.stalkMap_surjective x⟩

/-- 滑らかな開部分を通る任意の基底変換で、解消射は同型のまま。 -/
theorem isIso_over_open (π : Y ⟶ T) (U : T.Opens) [IsIso (π ∣_ U)]
    (j : X ⟶ T) (hj : ∀ x, j x ∈ U) : IsIso (pullback.snd π j) := by
  have hi : IsIso (pullback.snd π U.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]
    infer_instance
  have h : Set.range j ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hj x
  let a := IsOpenImmersion.lift U.ι j h
  have he : a ≫ U.ι = j := IsOpenImmersion.lift_fac U.ι j h
  have e := pullbackLeftPullbackSndIso_hom_snd π U.ι a
  have : IsIso (pullback.snd π (a ≫ U.ι)) := by
    apply (isIso_comp_left_iff (pullbackLeftPullbackSndIso π U.ι a).hom _).mp
    rw [e]
    infer_instance
  rwa [he] at this

variable {k : Type u} [Field k] [CharZero k] [IsIntegral X]
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
variable (f : T ⟶ X) [LocallyOfFiniteType (f ≫ s)] [Smooth (pullback.snd f (eta X))]

set_option backward.isDefEq.respectTransparency false in
/-- グラフ閉包 T の一般ファイバーが F(X) 上で滑らかなら、その全点が
T の k 上の滑らかな軌跡に入る。 -/
theorem genericFiber_mem_smoothLocus (z : ↥(pullback f (eta X))) :
    pullback.fst f (eta X) z ∈ (f ≫ s).smoothLocus := by
  have : Flat (eta X) := flatStalk X (genericPoint X)
  have : IsIso ((pullback.fst f (eta X)).stalkMap z) := stalkIso _ _
  rw [Scheme.Hom.mem_smoothLocus, ← RingHom.FormallySmooth.respectsIso.cancel_right_isIso
    _ ((pullback.fst f (eta X)).stalkMap z), ← CommRingCat.hom_comp,
    ← Scheme.Hom.stalkMap_comp]
  change ((pullback.fst f (eta X) ≫ f ≫ s).stalkMap z).hom.FormallySmooth
  rw [pullback.condition_assoc, Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
  apply RingHom.FormallySmooth.comp
  · rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
    apply RingHom.FormallySmooth.comp
    · rw [← Scheme.Hom.mem_smoothLocus]
      have h : ∀ y : Spec X.functionField, eta X y = genericPoint X := by
        intro y
        have he : y = IsLocalRing.closedPoint X.functionField :=
          Subsingleton.elim (α := PrimeSpectrum X.functionField) _ _
        rw [he]
        exact Scheme.fromSpecStalk_closedPoint
      rw [h]
      exact s.genericPoint_mem_smoothLocus_of_perfectField
    · apply RingHom.FormallySmooth.of_bijective
      exact (ConcreteCategory.isIso_iff_bijective _).mp (stalkIso (eta X) _)
  · rw [← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
    trivial

/-- 解消射を一般ファイバー全体へ引き戻す。 -/
theorem isIso_on_genericFiber (π : Y ⟶ T) [IsIso (π ∣_ (f ≫ s).smoothLocus)] :
    IsIso (pullback.snd π (pullback.fst f (eta X))) :=
  isIso_over_open π (f ≫ s).smoothLocus _ (genericFiber_mem_smoothLocus s f)

#print axioms isIso_on_genericFiber

end H4.Generic
