import H4ProjectiveField
import H4SpreadSource

/-!
# 16 変数射影二次曲面の閉埋め込み

冒頭の三補題は IAS 配布版 a3b7fb2d の
Desingularization/LogResolution/ResolutionOverIntegers/ProjectiveModels/
ClosedImmersionOfSurjectiveGradedMapSupplement.lean から移植。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Kap15.CorrectedChow
universe u
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
private theorem exists_mem_grade_map_eq_of_surjective {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜]
    [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) (n : ℕ) (y : B) (hy : y ∈ ℬ n) :
    ∃ x ∈ 𝒜 n, f x = y := by
  obtain ⟨x, rfl⟩ := hf y
  refine ⟨_, SetLike.coe_mem (DirectSum.decompose 𝒜 x n), ?_⟩
  rw [GradedRingHom.map_directSumDecompose 𝒜 ℬ f, DirectSum.decompose_of_mem_same ℬ hy]

private theorem away_map_surjective_of_surjective {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜]
    [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) {i : ℕ} (s : A) (hs : s ∈ 𝒜 i) :
    Function.Surjective (HomogeneousLocalization.Away.map f s) := by
  intro y
  obtain ⟨n, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective ℬ (f.map_mem hs) y
  obtain ⟨a, ha, rfl⟩ := exists_mem_grade_map_eq_of_surjective f hf _ b hb
  exact ⟨HomogeneousLocalization.Away.mk 𝒜 hs n a ha, HomogeneousLocalization.Away.map_mk f s hs n a ha⟩

theorem isClosedImmersion_projMap_of_surjective {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜]
    [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜))
    (hsurj : Function.Surjective f) : IsClosedImmersion (Proj.map f hf) := by
  refine IsZariskiLocalAtTarget.of_openCover (Proj.affineOpenCover 𝒜).openCover ?_
  intro k
  have hs : (k.2 : A) ∈ 𝒜 k.1 := k.2.2
  have hi : 0 < (k.1 : ℕ) := k.1.2
  have hsq : IsPullback (Proj.awayι ℬ (f k.2) (f.map_mem hs) hi)
      (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f (k.2 : A))))
      (Proj.map f hf) (Proj.awayι 𝒜 (k.2 : A) hs hi) := by
    refine (IsOpenImmersion.isPullback _ _ _ _ (Proj.awayι_comp_map f hf hi _ hs) ?_).flip
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen]
  have hg : IsClosedImmersion (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f (k.2 : A)))) :=
    IsClosedImmersion.spec_of_surjective _ (away_map_surjective_of_surjective f hsurj _ hs)
  have e := hsq.isoPullback_hom_snd
  change IsClosedImmersion (Limits.pullback.snd (Proj.map f hf) (Proj.awayι 𝒜 (k.2 : A) hs hi))
  rw [← Iso.inv_hom_id_assoc hsq.isoPullback (Limits.pullback.snd _ _), e]
  infer_instance


open QuadricCycle.Chart H4.LM
attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type} [Field F] (b : Fin 16 → F)

private def coneMap : MvPolynomial.homogeneousSubmodule (Fin 16) F →+*ᵍ pieces b where
  toRingHom := Ideal.Quotient.mk (equationIdeal b)
  map_mem {_ _} hx := ⟨_, hx, rfl⟩

private theorem irrelevant_le :
    HomogeneousIdeal.irrelevant (pieces b) ≤
      (HomogeneousIdeal.irrelevant _).map (coneMap b) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro i hi x hx
  obtain ⟨a, ha, rfl⟩ := (show x ∈ pieces b i from hx)
  exact Ideal.mem_map_of_mem (coneMap b)
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hi ha)

theorem quadric_embedding :
    ∃ f : projective b ⟶ projectiveSpace F 15, IsClosedImmersion f ∧
      f ≫ₛ projectiveMap F 15 = projectBase b := by
  let φ := coneMap b
  have h := irrelevant_le b
  refine ⟨Proj.map φ h, isClosedImmersion_projMap_of_surjective φ h
    (Ideal.Quotient.mk_surjective), ?_⟩
  apply (Proj.mapAffineOpenCover φ h).openCover.hom_ext
  intro t
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f,
    Proj.awayι_comp_map_assoc φ h t.1.2 _ t.2.2,
    projectiveMap, projectBase, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  congr 1

theorem qp_quadric : QuasiProjective (projectBase b) := by
  obtain ⟨f, hf, he⟩ := quadric_embedding b
  exact ⟨15, f, inferInstance, he⟩

#print axioms qp_quadric
end Kap15.CorrectedChow
end
