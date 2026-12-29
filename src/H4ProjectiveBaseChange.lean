import Mathlib

/-!
# Base change of finite projective space

Adapted from the anonymous Resolution project distributed by Bhatt and Kollár.
Mirror CBirkbeck/resolutionOfSingularities, a3b7fb2d5c8451b026ddd92aa40477c26adc55db.
Desingularization/LogResolution/ResolutionOverIntegers/
  ResolutionOverPerfectFields/Basic.lean (projective space and structure map)
  ProjectiveModels/{DehomogenizationAwayCharts,AwayChartBaseChange,ProjectiveSpaceBaseChange}.lean
Only the required definitions and proofs are kept, in the H4 namespace.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace H4.LM.ProjectiveBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev projectiveSpaceOfDim (R : Type u) [CommRing R] (N : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)

noncomputable def projectiveSpaceOfDim.toSpec (R : Type u) [CommRing R] (N : ℕ) : projectiveSpaceOfDim R N ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)))

end H4.LM.ProjectiveBaseChange

namespace H4.LM.ProjectiveBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev totalDegreeGrading (S : Type u) [CommRing S] (N : ℕ) :
    ℕ → Submodule S (MvPolynomial (Fin (N + 1)) S) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S

theorem X_mem_totalDegreeGrading_one (S : Type u) [CommRing S] (N : ℕ) (j : Fin (N + 1)) :
    (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) S) ∈ totalDegreeGrading S N 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X S j)

theorem eval₂_mul_of_isHomogeneous {S C σ : Type*} [CommRing S] [CommRing C] (f : S →+* C)
    (g : σ → C) (u : C) {p : MvPolynomial σ S} {n : ℕ} (hp : p.IsHomogeneous n) :
    MvPolynomial.eval₂ f (fun j => u * g j) p = u ^ n * MvPolynomial.eval₂ f g p := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

section

variable (S : Type u) [CommRing S] (N : ℕ) {y : MvPolynomial (Fin (N + 1)) S} (hy : y ∈ totalDegreeGrading S N 1)

noncomputable abbrev awayChartRing (y : MvPolynomial (Fin (N + 1)) S) :=
  HomogeneousLocalization.Away (totalDegreeGrading S N) y

noncomputable def varDivAway (j : Fin (N + 1)) : awayChartRing S N y :=
  HomogeneousLocalization.Away.mk (totalDegreeGrading S N) hy 1 (MvPolynomial.X j) (by simpa using X_mem_totalDegreeGrading_one S N j)

noncomputable def algebraMapAway (y : MvPolynomial (Fin (N + 1)) S) : S →+* awayChartRing S N y :=
  (algebraMap (totalDegreeGrading S N 0) (awayChartRing S N y)).comp (algebraMap S (totalDegreeGrading S N 0))

noncomputable def dehomogenize : MvPolynomial (Fin (N + 1)) S →+* awayChartRing S N y :=
  MvPolynomial.eval₂Hom (algebraMapAway S N y) (varDivAway S N hy)

theorem val_algebraMapAway (c : S) :
    (algebraMapAway S N y c).val = algebraMap (MvPolynomial (Fin (N + 1)) S) _ (MvPolynomial.C c) := by
  simp [algebraMapAway, HomogeneousLocalization.algebraMap_eq, HomogeneousLocalization.fromZeroRingHom]
  rfl

end

end H4.LM.ProjectiveBaseChange

namespace H4.LM.ProjectiveBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (S : Type u) [CommRing S] (N : ℕ) {y : MvPolynomial (Fin (N + 1)) S} (hy : y ∈ totalDegreeGrading S N 1)

theorem dehomogenize_eq_mk {n : ℕ} {p : MvPolynomial (Fin (N + 1)) S} (hp : p ∈ totalDegreeGrading S N n) :
    dehomogenize S N hy p = HomogeneousLocalization.Away.mk (totalDegreeGrading S N) hy n p (by simpa using hp) := by
  apply HomogeneousLocalization.val_injective
  set u : Localization (Submonoid.powers y) := Localization.mk 1 ⟨y, 1, pow_one y⟩ with hu
  have h1 : (dehomogenize S N hy p).val = MvPolynomial.eval₂
      ((algebraMap (MvPolynomial (Fin (N + 1)) S) (Localization (Submonoid.powers y))).comp
        MvPolynomial.C) (fun j => u * algebraMap (MvPolynomial (Fin (N + 1)) S) (Localization (Submonoid.powers y))
          (MvPolynomial.X j)) p := by
    change algebraMap (awayChartRing S N y) (Localization (Submonoid.powers y))
      (MvPolynomial.eval₂Hom _ _ p) = _
    rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext j
    change (varDivAway S N hy j).val = _
    rw [varDivAway, HomogeneousLocalization.Away.val_mk, hu, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  rw [h1, eval₂_mul_of_isHomogeneous _ _ _ ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hp)]
  have h2 : MvPolynomial.eval₂
      ((algebraMap (MvPolynomial (Fin (N + 1)) S) (Localization (Submonoid.powers y))).comp
        MvPolynomial.C) (fun j => algebraMap (MvPolynomial (Fin (N + 1)) S) (Localization (Submonoid.powers y))
          (MvPolynomial.X j)) p = algebraMap _ _ p := by
    have := MvPolynomial.eval₂_comp_left
      (algebraMap (MvPolynomial (Fin (N + 1)) S) (Localization (Submonoid.powers y)))
      MvPolynomial.C MvPolynomial.X p
    rw [MvPolynomial.eval₂_eta] at this
    exact this.symm
  rw [h2, HomogeneousLocalization.Away.val_mk, hu, Localization.mk_pow,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

theorem dehomogenize_surjective : Function.Surjective (dehomogenize S N hy) := by
  intro a
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (totalDegreeGrading S N) hy a
  exact ⟨p, dehomogenize_eq_mk S N hy (by simpa using hp)⟩

theorem dehomogenize_self : dehomogenize S N hy y = 1 := by
  rw [dehomogenize_eq_mk S N hy (n := 1) hy]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  convert Localization.mk_self (⟨y ^ 1, 1, rfl⟩ : Submonoid.powers y) using 2
  simp

end

end H4.LM.ProjectiveBaseChange

namespace H4.LM.ProjectiveBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (N : ℕ)

noncomputable def mapGradedRingHom : totalDegreeGrading R N →+*ᵍ totalDegreeGrading R' N where
  toRingHom := MvPolynomial.map φ
  map_mem {_ _} hx := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).map _)

theorem mapGradedRingHom_apply (x : MvPolynomial (Fin (N + 1)) R) : mapGradedRingHom φ N x = MvPolynomial.map φ x := rfl

variable {y : MvPolynomial (Fin (N + 1)) R} (hy : y ∈ totalDegreeGrading R N 1)

include hy in
theorem mapGradedRingHom_mem_totalDegreeGrading_one : mapGradedRingHom φ N y ∈ totalDegreeGrading R' N 1 := (mapGradedRingHom φ N).map_mem hy

noncomputable abbrev awayMapOfBaseChange : awayChartRing R N y →+* awayChartRing R' N (mapGradedRingHom φ N y) :=
  HomogeneousLocalization.Away.map (mapGradedRingHom φ N) y

theorem awayMapOfBaseChange_dehomogenize_of_mem {n : ℕ} {p : MvPolynomial (Fin (N + 1)) R} (hp : p ∈ totalDegreeGrading R N n) :
    awayMapOfBaseChange φ N (dehomogenize R N hy p) = dehomogenize R' N (mapGradedRingHom_mem_totalDegreeGrading_one φ N hy) (MvPolynomial.map φ p) := by
  rw [dehomogenize_eq_mk R N hy hp, dehomogenize_eq_mk R' N (mapGradedRingHom_mem_totalDegreeGrading_one φ N hy)
    (show MvPolynomial.map φ p ∈ totalDegreeGrading R' N n from (mapGradedRingHom φ N).map_mem hp)]
  rw [awayMapOfBaseChange, HomogeneousLocalization.Away.map_mk]
  rfl

theorem awayMapOfBaseChange_comp_dehomogenize :
    (awayMapOfBaseChange φ N).comp (dehomogenize R N hy) = (dehomogenize R' N (mapGradedRingHom_mem_totalDegreeGrading_one φ N hy)).comp (MvPolynomial.map φ) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact awayMapOfBaseChange_dehomogenize_of_mem φ N hy (n := 0)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ c))
  · intro j
    exact awayMapOfBaseChange_dehomogenize_of_mem φ N hy (X_mem_totalDegreeGrading_one R N j)

include hy in
theorem awayMapOfBaseChange_algebraMapAway (c : R) : awayMapOfBaseChange φ N (algebraMapAway R N y c) = algebraMapAway R' N (mapGradedRingHom φ N y) (φ c) := by
  have := congr($(awayMapOfBaseChange_comp_dehomogenize φ N hy) (MvPolynomial.C c))
  simpa [dehomogenize] using this

end

end H4.LM.ProjectiveBaseChange

namespace H4.LM.ProjectiveBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] (N : ℕ)
  {y : MvPolynomial (Fin (N + 1)) R} (hy : y ∈ totalDegreeGrading R N 1)

@[instance_reducible]
noncomputable def algebraAwayChartRing (R : Type u) [CommRing R] (N : ℕ) (y : MvPolynomial (Fin (N + 1)) R) :
    Algebra R (awayChartRing R N y) :=
  (algebraMapAway R N y).toAlgebra

attribute [local instance] algebraAwayChartRing

open TensorProduct

noncomputable def evalToTensorAway : MvPolynomial (Fin (N + 1)) R' →+* (awayChartRing R N y ⊗[R] R') :=
  MvPolynomial.eval₂Hom Algebra.TensorProduct.includeRight.toRingHom
    (fun j => Algebra.TensorProduct.includeLeftRingHom (varDivAway R N hy j))

theorem evalToTensorAway_comp_map : (evalToTensorAway N hy).comp (MvPolynomial.map (algebraMap R R')) =
    Algebra.TensorProduct.includeLeftRingHom.comp (dehomogenize R N hy) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, MvPolynomial.map_C, evalToTensorAway, dehomogenize, MvPolynomial.eval₂Hom_C]
    exact (Algebra.TensorProduct.includeRight.commutes c).trans rfl
  · intro j
    simp [evalToTensorAway, dehomogenize]

theorem evalToTensorAway_mapGradedRingHom : evalToTensorAway N hy (mapGradedRingHom (algebraMap R R') N y) = 1 := by
  rw [mapGradedRingHom_apply, ← RingHom.comp_apply, evalToTensorAway_comp_map, RingHom.comp_apply, dehomogenize_self, map_one]

noncomputable def localizationToTensorAway : Localization (Submonoid.powers (mapGradedRingHom (algebraMap R R') N y)) →+*
    (awayChartRing R N y ⊗[R] R') :=
  IsLocalization.lift (M := Submonoid.powers (mapGradedRingHom (algebraMap R R') N y)) (g := evalToTensorAway N hy)
    (fun s => by obtain ⟨n, hn⟩ := s.2; rw [← hn, map_pow, evalToTensorAway_mapGradedRingHom]; simp)

noncomputable def awayBaseChangeToTensor : awayChartRing R' N (mapGradedRingHom (algebraMap R R') N y) →+* (awayChartRing R N y ⊗[R] R') :=
  (localizationToTensorAway N hy).comp (algebraMap _ _)

theorem awayBaseChangeToTensor_comp_dehomogenize : (awayBaseChangeToTensor N hy).comp (dehomogenize R' N (mapGradedRingHom_mem_totalDegreeGrading_one (algebraMap R R') N hy)) = evalToTensorAway N hy := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, dehomogenize, MvPolynomial.eval₂Hom_C]
    change localizationToTensorAway N hy (algebraMapAway R' N _ c).val = _
    rw [val_algebraMapAway, localizationToTensorAway, IsLocalization.lift_eq]
  · intro j
    have key : (varDivAway R' N (mapGradedRingHom_mem_totalDegreeGrading_one (algebraMap R R') N hy) j).val *
        algebraMap (MvPolynomial (Fin (N + 1)) R') (Localization (Submonoid.powers (mapGradedRingHom (algebraMap R R') N y)))
          (mapGradedRingHom (algebraMap R R') N y) = algebraMap (MvPolynomial (Fin (N + 1)) R')
            (Localization (Submonoid.powers (mapGradedRingHom (algebraMap R R') N y))) (MvPolynomial.X j) := by
      rw [varDivAway, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
      simp
    have h2 := congrArg (localizationToTensorAway N hy) key
    rw [map_mul, localizationToTensorAway, IsLocalization.lift_eq, IsLocalization.lift_eq, evalToTensorAway_mapGradedRingHom, mul_one] at h2
    simp only [RingHom.comp_apply, dehomogenize, MvPolynomial.eval₂Hom_X']
    exact h2

include hy in
theorem isPushout_awayChartRing :
    IsPushout (CommRingCat.ofHom (algebraMapAway R N y)) (CommRingCat.ofHom (algebraMap R R'))
      (CommRingCat.ofHom (awayMapOfBaseChange (algebraMap R R') N))
      (CommRingCat.ofHom (algebraMapAway R' N (mapGradedRingHom (algebraMap R R') N y))) := by
  have hP := CommRingCat.isPushout_tensorProduct R (awayChartRing R N y) R'
  have w : CommRingCat.ofHom (algebraMap R (awayChartRing R N y)) ≫
      CommRingCat.ofHom (awayMapOfBaseChange (algebraMap R R') N) =
      CommRingCat.ofHom (algebraMap R R') ≫
        CommRingCat.ofHom (algebraMapAway R' N (mapGradedRingHom (algebraMap R R') N y)) := by
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    exact awayMapOfBaseChange_algebraMapAway (algebraMap R R') N hy c
  have hθl := hP.inl_desc _ _ w
  have hθr := hP.inr_desc _ _ w
  set θ := hP.desc _ _ w
  have h1 : θ.hom.comp (evalToTensorAway N hy) = dehomogenize R' N (mapGradedRingHom_mem_totalDegreeGrading_one (algebraMap R R') N hy) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have := congr($(hθr).hom c)
      simpa [evalToTensorAway, dehomogenize] using this
    · intro j
      have := congr($(hθl).hom (varDivAway R N hy j))
      have h3 := congr($(awayMapOfBaseChange_comp_dehomogenize (algebraMap R R') N hy) (MvPolynomial.X j))
      simp only [RingHom.comp_apply, dehomogenize, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X] at h3
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
      simp only [RingHom.comp_apply, evalToTensorAway, dehomogenize, MvPolynomial.eval₂Hom_X']
      rw [this, h3]
  let e : CommRingCat.of (awayChartRing R N y ⊗[R] R') ≅ CommRingCat.of (awayChartRing R' N (mapGradedRingHom (algebraMap R R') N y)) :=
    { hom := θ
      inv := CommRingCat.ofHom (awayBaseChangeToTensor (R' := R') N hy)
      hom_inv_id := by
        apply hP.hom_ext
        · rw [reassoc_of% hθl, Category.comp_id]
          refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
          obtain ⟨p, rfl⟩ := dehomogenize_surjective R N hy a
          have h4 := congr($(awayMapOfBaseChange_comp_dehomogenize (algebraMap R R') N hy) p)
          have h5 := congr($(awayBaseChangeToTensor_comp_dehomogenize (R' := R') N hy) (MvPolynomial.map (algebraMap R R') p))
          have h6 := congr($(evalToTensorAway_comp_map (R' := R') N hy) p)
          simp only [RingHom.comp_apply] at h4 h5 h6
          simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
          rw [h4, h5, h6]
        · rw [reassoc_of% hθr, Category.comp_id]
          refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
          have h5 := congr($(awayBaseChangeToTensor_comp_dehomogenize (R' := R') N hy) (MvPolynomial.C c))
          simp only [RingHom.comp_apply, dehomogenize, MvPolynomial.eval₂Hom_C] at h5
          simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
          rw [h5]
          simp [evalToTensorAway]
      inv_hom_id := by
        refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
        obtain ⟨q, rfl⟩ := dehomogenize_surjective R' N (mapGradedRingHom_mem_totalDegreeGrading_one (algebraMap R R') N hy) b
        have h5 := congr($(awayBaseChangeToTensor_comp_dehomogenize (R' := R') N hy) q)
        have h7 := congr($(h1) q)
        simp only [RingHom.comp_apply] at h5 h7
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
          CommRingCat.hom_id, RingHom.id_apply]
        rw [h5, h7] }
  exact hP.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp) (by simp)
    (by simpa [e] using hθl) (by simpa [e] using hθr)

end

end H4.LM.ProjectiveBaseChange

namespace H4.LM.ProjectiveBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

theorem irrelevant_le_span_X (S : Type u) [CommRing S] (N : ℕ) :
    (HomogeneousIdeal.irrelevant (totalDegreeGrading S N)).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) S)) := by
  classical
  intro z hz
  rw [← DirectSum.sum_support_decompose (totalDegreeGrading S N) z]
  refine Ideal.sum_mem _ fun c _ => ?_
  by_cases hc0 : c = 0
  · subst hc0
    convert Ideal.zero_mem _
    exact hz
  · have hmem : ((DirectSum.decompose (totalDegreeGrading S N) z c : MvPolynomial (Fin (N + 1)) S)).IsHomogeneous c :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).1 (SetLike.coe_mem _)
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hdeg := hmem (MvPolynomial.mem_support_iff.mp hm)
    by_contra h
    push Not at h
    have : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
    subst this
    simp at hdeg
    exact hc0 hdeg.symm

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (N : ℕ)

theorem irrelevant_le_map_mapGradedRingHom : HomogeneousIdeal.irrelevant (totalDegreeGrading R' N) ≤
    (HomogeneousIdeal.irrelevant (totalDegreeGrading R N)).map (mapGradedRingHom φ N) := by
  intro b hb
  have h1 := irrelevant_le_span_X R' N hb
  show b ∈ (HomogeneousIdeal.irrelevant (totalDegreeGrading R N)).toIdeal.map (mapGradedRingHom φ N)
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨j, rfl⟩
  have hj : (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) R) ∈
      HomogeneousIdeal.irrelevant (totalDegreeGrading R N) :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (X_mem_totalDegreeGrading_one R N j)
  have h2 := Ideal.mem_map_of_mem (mapGradedRingHom φ N) hj
  simpa [mapGradedRingHom_apply] using h2

noncomputable abbrev projectiveSpaceBaseChangeMap : projectiveSpaceOfDim R' N ⟶ projectiveSpaceOfDim R N := Proj.map (mapGradedRingHom φ N) (irrelevant_le_map_mapGradedRingHom φ N)

theorem awayι_comp_toSpec (S : Type u) [CommRing S] (N : ℕ) {y : MvPolynomial (Fin (N + 1)) S}
    (hy : y ∈ totalDegreeGrading S N 1) :
    Proj.awayι (totalDegreeGrading S N) y hy one_pos ≫ projectiveSpaceOfDim.toSpec S N =
      Spec.map (CommRingCat.ofHom (algebraMapAway S N y)) := by
  rw [projectiveSpaceOfDim.toSpec, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

end H4.LM.ProjectiveBaseChange

namespace H4.LM.ProjectiveBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (N : ℕ)

noncomputable def chartOpenCover (R : Type u) [CommRing R] (N : ℕ) : (projectiveSpaceOfDim R N).OpenCover :=
  (Proj.affineOpenCoverOfIrrelevantLESpan (totalDegreeGrading R N) (fun j => MvPolynomial.X j) (m := fun _ => 1)
    (X_mem_totalDegreeGrading_one R N) (fun _ => one_pos) (by simpa using irrelevant_le_span_X R N)).openCover

theorem isPullback_projectiveSpaceOfDim : IsPullback (projectiveSpaceBaseChangeMap φ N) (projectiveSpaceOfDim.toSpec R' N) (projectiveSpaceOfDim.toSpec R N)
    (Spec.map (CommRingCat.ofHom φ)) := by
  let _ := φ.toAlgebra
  refine Scheme.isPullback_of_openCover _ _ _ _ (chartOpenCover R N) fun (i : Fin (N + 1)) => ?_
  have hy := X_mem_totalDegreeGrading_one R N i
  have hO : IsPullback (Proj.awayι (totalDegreeGrading R' N) (mapGradedRingHom φ N (MvPolynomial.X i)) (mapGradedRingHom_mem_totalDegreeGrading_one φ N hy) one_pos)
      (Spec.map (CommRingCat.ofHom (awayMapOfBaseChange φ N))) (projectiveSpaceBaseChangeMap φ N)
      (Proj.awayι (totalDegreeGrading R N) (MvPolynomial.X i) hy one_pos) :=
    (IsOpenImmersion.isPullback _ _ _ _
      (Proj.awayι_comp_map (mapGradedRingHom φ N) (irrelevant_le_map_mapGradedRingHom φ N) one_pos (MvPolynomial.X i) hy)
      (by rw [Proj.opensRange_awayι, Proj.opensRange_awayι]; rfl)).flip
  have hS := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_awayChartRing (R' := R') N hy)
  refine hS.of_iso hO.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom]
    exact hO.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom, Category.comp_id]
    change _ = hO.isoPullback.hom ≫ pullback.fst _ _ ≫ projectiveSpaceOfDim.toSpec R' N
    rw [hO.isoPullback_hom_fst_assoc, awayι_comp_toSpec]
  · simp only [Iso.refl_hom, Category.comp_id]
    exact (awayι_comp_toSpec R N hy).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]

end H4.LM.ProjectiveBaseChange

#print axioms H4.LM.ProjectiveBaseChange.isPullback_projectiveSpaceOfDim
