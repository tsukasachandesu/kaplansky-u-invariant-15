import H4Resolution
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.NoetherNormalization

/-!
# 比較用モデルの一般点の高さ

環の次元の計算は TauCeti の RingTheory/KrullDimension/{Integral,FiniteType}.lean
（Copyright (c) 2026 The Tau Ceti contributors, Apache-2.0）を Lean 4.33.1 に移植。
スキームの部分は全ての非空アフィン開が同じ関数体を持つことを使う。
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Order
namespace H4.LM

theorem dimIntegral (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro P Q h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (show P.asIdeal < Q.asIdeal from h)
  · rw [ringKrullDim, Order.krullDim]
    refine iSup_le fun l ↦ ?_
    obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective R S l.head
    have : P.asIdeal.LiesOver l.head.asIdeal :=
      ⟨by rw [← hP, PrimeSpectrum.comap_asIdeal, Ideal.under_def]⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L

private theorem dimFraction (k A K : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra A K] [Algebra k K]
    [IsScalarTower k A K] [IsFractionRing A K] :
    ringKrullDim A = (Algebra.trdeg k K).toNat := by
  have := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  rw [← trdeg_add_eq k A (A := K), trdeg_eq_zero (R := A) (A := K), add_zero]
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  algebraize [g.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  rw [dimIntegral (MvPolynomial (Fin s) k) A, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add, ← trdeg_add_eq k (MvPolynomial (Fin s) k) (A := A),
    MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A)]
  simp

variable {k : Type} [Field k] {Y : Scheme.{0}} [IsIntegral Y]

set_option backward.isDefEq.respectTransparency false in
private theorem dimAffine (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (U : Y.Opens) [Nonempty U] (hU : IsAffineOpen U) :
    letI := (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ q)).hom.toAlgebra
    Order.krullDim ↥(Spec Γ(Y, U)) = ((Algebra.trdeg k Y.functionField).toNat : WithBot ℕ∞) ∧
      Algebra.trdeg k Y.functionField < Cardinal.aleph0 := by
  let e := (Scheme.ΓSpecIso (.of k)).inv
  have eq : Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ q) =
      e ≫ q.app ⊤ ≫ Y.presheaf.germ (q ⁻¹ᵁ ⊤) (genericPoint Y) trivial := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_comp]
    change _ = (Spec.map (Y.presheaf.germ ⊤ (genericPoint Y) trivial) ≫
      Spec.map q.appTop) ≫ Spec.map e
    rw [← Scheme.fromSpecStalk_toSpecΓ, Category.assoc _ _ (Spec.map q.appTop),
      ← Scheme.toSpecΓ_naturality]
    simp [e]
  rw [eq]
  let a := e ≫ q.appLE ⊤ U (by simp)
  let : Algebra k Γ(Y,U) := a.hom.toAlgebra
  let : Algebra k Y.functionField := (e ≫ q.app ⊤ ≫ Y.presheaf.germ (q ⁻¹ᵁ ⊤) (genericPoint Y) trivial).hom.toAlgebra
  have : Algebra.FiniteType k Γ(Y,U) :=
    (q.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      (RingHom.FiniteType.of_surjective e.hom (ConcreteCategory.bijective_of_isIso e).2)
  have : IsScalarTower k Γ(Y,U) Y.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change (e ≫ q.app ⊤ ≫ Y.presheaf.germ (q ⁻¹ᵁ ⊤) (genericPoint Y) trivial).hom x = (a ≫ Y.germToFunctionField U).hom x
    simp only [a, Scheme.Hom.appLE, Scheme.germToFunctionField, Category.assoc,
      TopCat.Presheaf.germ_res]
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  rw [Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum Γ(Y,U)),
    Order.krullDim_orderDual]
  refine ⟨dimFraction k Γ(Y,U) Y.functionField, ?_⟩
  have := IsLocalization.isAlgebraic Y.functionField (nonZeroDivisors Γ(Y,U))
  rw [← trdeg_add_eq k Γ(Y,U) (A := Y.functionField),
    trdeg_eq_zero (R := Γ(Y,U)) (A := Y.functionField), add_zero]
  exact trdeg_lt_aleph0_of_finiteType

/-- 有限型の整スキームの次元を、一般点で誘導される体拡大で計算する。 -/
theorem krullDim_trdeg (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] :
    letI := (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ q)).hom.toAlgebra
    Order.krullDim Y = ((Algebra.trdeg k Y.functionField).toNat : WithBot ℕ∞) ∧
      Algebra.trdeg k Y.functionField < Cardinal.aleph0 := by
  obtain ⟨V, hV, hy, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := genericPoint Y) trivial
  have : Nonempty V := ⟨⟨_, hy⟩⟩
  obtain ⟨hd, hf⟩ := dimAffine q V hV
  refine ⟨?_, hf⟩
  have h : Order.krullDim Y = Order.krullDim ↥(Spec Γ(Y,V)) := by
    apply le_antisymm
    · rw [Order.krullDim_eq_iSup_coheight]
      refine iSup_le fun x ↦ ?_
      obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
      have : Nonempty U := ⟨⟨_, hx⟩⟩
      rw [hd, ← (dimAffine q U hU).1]
      obtain ⟨z, rfl⟩ := (show x ∈ Set.range hU.fromSpec by rwa [hU.range_fromSpec])
      rw [coheight_eq_of_isOpenImmersion]
      exact Order.coheight_le_krullDim z
    · exact Order.krullDim_le_of_strictMono hV.fromSpec fun _ _ ↦
        (and_congr hV.fromSpec.isEmbedding.toIsInducing.specializes_iff
          (not_congr hV.fromSpec.isEmbedding.toIsInducing.specializes_iff)).mpr
  exact h.trans hd

/-- 非空な開部分に制限しても整スキームの一般点の高さは変わらない。 -/
theorem genericHeightOpen {W : Scheme.{0}} [IsIntegral W] (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (u : W ⟶ Y) [IsOpenImmersion u] :
    Order.height (genericPoint Y) = Order.height (genericPoint W) := by
  have h : Order.krullDim Y = Order.krullDim W := by
    apply le_antisymm
    · let w := genericPoint W
      obtain ⟨V, hV, hw, hVW⟩ := exists_isAffineOpen_mem_and_subset
        (show u w ∈ u.opensRange from ⟨w,rfl⟩)
      have : Nonempty V := ⟨⟨_, hw⟩⟩
      let j := IsOpenImmersion.lift u hV.fromSpec (by
        rw [hV.range_fromSpec]; exact hVW)
      have : IsOpenImmersion j := by unfold j; infer_instance
      refine le_trans ?_ (Order.krullDim_le_of_strictMono j (fun x y ↦
        (and_congr j.isEmbedding.toIsInducing.specializes_iff
          (not_congr j.isEmbedding.toIsInducing.specializes_iff)).mpr))
      rw [(dimAffine p V hV).1, (krullDim_trdeg p).1]
    · exact Order.krullDim_le_of_strictMono u fun _ _ ↦
        (and_congr u.isEmbedding.toIsInducing.specializes_iff
          (not_congr u.isEmbedding.toIsInducing.specializes_iff)).mpr
  exact WithBot.coe_injective (show (Order.height (⊤ : Y) : WithBot ℕ∞) =
    Order.height (⊤ : W) by rw [Order.height_top_eq_krullDim,
      Order.height_top_eq_krullDim, h])

theorem openHeight {X : Scheme.{0}} (p : X ⟶ Spec (.of k)) : OpenHeight p := by
  intro a W hW
  exact genericHeightOpen (a.f ≫ p) W.ι

#print axioms krullDim_trdeg
#print axioms openHeight
end H4.LM
end
