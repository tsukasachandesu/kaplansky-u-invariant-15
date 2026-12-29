import H4ProjectiveCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafData

/-!
# 射影空間上のイデアル層の斉次生成元

一枚の標準開での生成元に座標のべきを掛け、他の標準開でも
イデアルに入るように分母を払う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM.ProjectiveIdeal
open Segre ProjectiveBaseChange HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {m : ℕ} {T : Scheme.{0}}
abbrev Poly (k : Type) [Field k] (m : ℕ) := MvPolynomial (Fin (m+1)) k
abbrev dehom (k : Type) [Field k] (i : Fin (m+1)) :=
  dehomogenize k m (X_mem_totalDegreeGrading_one k m i)

variable {i j : Fin (m+1)}

theorem eval_transition (f : T ⟶ Spec (.of (RingAt k i)))
    (g : T ⟶ Spec (.of (RingAt k j))) (w : f ≫ chart k i = g ≫ chart k j)
    {d : ℕ} {p : Poly k m} (hp : p ∈ totalDegreeGrading k m d) :
    read f (dehom k i p) = coord f j ^ d * read g (dehom k j p) := by
  have coeff : (read f).comp (algebraMapAway k m (MvPolynomial.X i)) =
      (read g).comp (algebraMapAway k m (MvPolynomial.X j)) := by
    have h := congrArg (fun a => a ≫ projectiveMap k m) w
    simp only [Category.assoc, chart_base] at h
    apply RingHom.ext
    intro x
    simpa only [RingHom.comp_apply, read_spec] using congrArg (fun a => read a x) h
  rw [dehom, dehom, dehomogenize, dehomogenize, ← RingHom.comp_apply,
    MvPolynomial.comp_eval₂Hom, ← RingHom.comp_apply (read g), MvPolynomial.comp_eval₂Hom, coeff]
  have hv : (fun l => read f (varDivAway k m (X_mem_totalDegreeGrading_one k m i) l)) =
      fun l => coord f j * coord g l := funext (transition f g w)
  rw [hv]
  exact eval₂_mul_of_isHomogeneous _ (coord g) _ ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp)

abbrev globalIdeal {X : Scheme.{0}} [IsAffine X] (I : X.IdealSheafData) :=
  I.ideal ⟨⊤, isAffineOpen_top X⟩

variable (J : (projectiveSpaceOfDim k m).IdealSheafData)

def atChart (i : Fin (m+1)) : Ideal (RingAt k i) :=
  (globalIdeal (J.comap (chart k i))).map (Scheme.ΓSpecIso (.of (RingAt k i))).hom.hom

theorem atChart_map [IsAffine T] (f : T ⟶ Spec (.of (RingAt k i))) :
    (atChart J i).map (read f) = globalIdeal (J.comap (f ≫ chart k i)) := by
  rw [atChart, Segre.read, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id_assoc,
    Scheme.IdealSheafData.comap_comp]
  exact ((J.comap (chart k i)).comap_ideal_top_eq_map_appTop f).symm

private theorem spec_read {R A : Type} [CommRing R] [CommRing A] (a : R →+* A) :
    read (Spec.map (CommRingCat.ofHom a)) = (Scheme.ΓSpecIso (.of A)).inv.hom.comp a := by
  unfold Segre.read
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem clear_denominator {d : ℕ} {p : Poly k m} (hp : p ∈ totalDegreeGrading k m d)
    (h : dehom k i p ∈ atChart J i) (j : Fin (m+1)) :
    ∃ t : ℕ, variableAt k j i ^ t * dehom k j p ∈ atChart J j := by
  let G := totalDegreeGrading k m
  let hi := X_mem_totalDegreeGrading_one k m i
  let hj := X_mem_totalDegreeGrading_one k m j
  let b := awayMap G hi (f := MvPolynomial.X j) rfl
  let a := awayMap G hj (mul_comm (MvPolynomial.X j) (MvPolynomial.X i))
  let f := Spec.map (CommRingCat.ofHom b)
  let g := Spec.map (CommRingCat.ofHom a)
  have w : f ≫ chart k j = g ≫ chart k i := by
    unfold f g b a
    rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  have hmem : read f (dehom k j p) ∈ (atChart J j).map (read f) := by
    rw [atChart_map, w, ← atChart_map, eval_transition f g w hp]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h)
  have hb : b (dehom k j p) ∈ (atChart J j).map b := by
    unfold f at hmem
    rw [spec_read, ← Ideal.map_map, RingHom.comp_apply] at hmem
    have hbij := ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (Away G (MvPolynomial.X j * MvPolynomial.X i)))).inv
    obtain ⟨x,hx,he⟩ := (Ideal.mem_map_iff_of_surjective _ hbij.2).mp hmem
    rwa [hbij.1 he] at hx
  let := b.toAlgebra
  have e : Away.isLocalizationElem hj hi = variableAt k j i := by
    unfold Away.isLocalizationElem variableAt varDivAway
    simp
  have hl := Away.isLocalization_mul hj hi rfl one_ne_zero
  rw [e] at hl
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (variableAt k j i))
      (Away G (MvPolynomial.X j * MvPolynomial.X i)) (atChart J j) (dehom k j p)).mp hb
  exact ⟨t, ht⟩

private theorem extend_generator (x : RingAt k i) (hx : x ∈ atChart J i) :
    ∃ r : ℕ, ∀ d ≥ r, ∃ p : Poly k m, p ∈ totalDegreeGrading k m d ∧
      dehom k i p = x ∧ ∀ j, dehom k j p ∈ atChart J j := by
  obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective _ (X_mem_totalDegreeGrading_one k m i) x
  have hp' : p ∈ totalDegreeGrading k m n := by simpa using hp
  have he : dehom k i p = _ := dehomogenize_eq_mk k m (X_mem_totalDegreeGrading_one k m i) hp'
  rw [← he] at hx
  choose t ht using clear_denominator J hp' hx
  refine ⟨Finset.univ.sup t + n, fun d hd => ⟨MvPolynomial.X i ^ (d-n) * p, ?_, ?_, ?_⟩⟩
  · have h := SetLike.mul_mem_graded
      (SetLike.pow_mem_graded (d-n) (X_mem_totalDegreeGrading_one k m i)) hp'
    rwa [smul_eq_mul, mul_one, Nat.sub_add_cancel (by omega)] at h
  · rw [map_mul, map_pow, dehom, dehomogenize_self k m (X_mem_totalDegreeGrading_one k m i),
      one_pow, one_mul]
    exact he
  · intro j
    have hj : t j ≤ Finset.univ.sup t := Finset.le_sup (f := t) (Finset.mem_univ j)
    rw [map_mul, map_pow]
    have e : dehom k j (MvPolynomial.X i) = variableAt k j i := by
      simp [dehom, dehomogenize, variableAt]
    rw [e, show d - n = (d - n - t j) + t j by omega, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ (ht j)

/-- すべての標準開で同時にイデアルを生成する、共通次数の有限個の式。 -/
theorem generators :
    ∃ (n d : ℕ) (p : Fin (n+1) → Poly k m), (∀ l, p l ∈ totalDegreeGrading k m d) ∧
      ∀ i, atChart J i = Ideal.span (Set.range (fun l => dehom k i (p l))) := by
  classical
  have hfg (i : Fin (m+1)) : (atChart J i).FG := by
    have : IsNoetherianRing (RingAt k i) := isNoetherianRing_of_surjective _ _
      (dehom k i) (dehomogenize_surjective k m (X_mem_totalDegreeGrading_one k m i))
    exact Ideal.fg_of_isNoetherianRing _
  choose s hs using hfg
  let L := Σ i, ↥(s i)
  have hex (z : L) := extend_generator J z.2.val
    (show z.2.val ∈ atChart J z.1 by rw [← hs]; exact Submodule.subset_span z.2.property)
  choose r hr using hex
  let d := Finset.univ.sup r
  choose g hg hx hi using fun z => hr z d (Finset.le_sup (Finset.mem_univ z))
  let e : Option L ≃ Fin (Fintype.card L + 1) := Fintype.equivOfCardEq (by simp)
  let p (l : Fin (Fintype.card L + 1)) : Poly k m := (e.symm l).elim 0 g
  refine ⟨_, d, p, ?_, ?_⟩
  · intro l
    unfold p
    cases e.symm l with
    | none => exact Submodule.zero_mem _
    | some z => exact hg z
  · intro i
    apply le_antisymm
    · rw [← hs i]
      apply Submodule.span_le.mpr
      intro x h
      refine Ideal.subset_span ⟨e (some ⟨i,⟨x,h⟩⟩), ?_⟩
      simpa [p] using hx ⟨i, ⟨x,h⟩⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨l,rfl⟩
      change dehom k i (p l) ∈ atChart J i
      unfold p
      cases e.symm l with
      | none => simp
      | some z => exact hi z i

#print axioms generators
end H4.LM.ProjectiveIdeal
end
