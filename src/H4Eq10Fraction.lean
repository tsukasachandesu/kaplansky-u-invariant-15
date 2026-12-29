import H4Eq8Window
import H4Coordinates

/-! # 指定した体値点を、評価と同じ分数体の射として読む -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.LM
open Kap15 Kap15.Hilbert H4.LM.Corrected.Pencil.ImageChart H4.LM.Segre
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
variable {E : Type} [Field E]
open scoped nonZeroDivisors

theorem fractional_point (p : Spec (.of E) ⟶ X) (U : X.Opens)
    (hu : IsAffineOpen U) (hp : ⊤ ≤ p ⁻¹ᵁ U)
    (inj : Function.Injective (atPoint p U hp))
    (gen : ∀ z : E, ∃ x y, z = atPoint p U hp x / atPoint p U hp y) :
    Flat p ∧ IsPreimmersion p := by
  let := (atPoint p U hp).toAlgebra
  have : FaithfulSMul Γ(X,U) E := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  have := IsFractionRing.of_field Γ(X,U) E gen
  let d := Spec.map (CommRingCat.ofHom (algebraMap Γ(X,U) E))
  have : IsPreimmersion d := IsPreimmersion.of_isLocalization Γ(X,U)⁰
  have : Flat d := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat E Γ(X,U)⁰))
  have e : d ≫ₘ hu.fromSpec = Spec.map (Scheme.ΓSpecIso (.of E)).hom ≫ₘ
      (isAffineOpen_top _).fromSpec ≫ₘ p := by
    change Spec.map (p.appLE U ⊤ hp ≫ₘ (Scheme.ΓSpecIso (.of E)).hom) ≫ₘ _ = _
    rw [Spec.map_comp,Category.assoc,IsAffineOpen.SpecMap_appLE_fromSpec]
  have : IsIso (isAffineOpen_top (Spec (.of E))).fromSpec := by
    rw [IsAffineOpen.fromSpec_top]; infer_instance
  rw [← MorphismProperty.cancel_left_of_respectsIso @Flat (isAffineOpen_top _).fromSpec,
    ← MorphismProperty.cancel_left_of_respectsIso @IsPreimmersion (isAffineOpen_top _).fromSpec,
    ← MorphismProperty.cancel_left_of_respectsIso @Flat (Spec.map (Scheme.ΓSpecIso (.of E)).hom),
    ← MorphismProperty.cancel_left_of_respectsIso @IsPreimmersion (Spec.map (Scheme.ΓSpecIso (.of E)).hom),
    ← e]
  constructor <;> infer_instance

variable [Algebra k E] {n : ℕ}

theorem row_fraction (b : Spec (.of E) ⟶ projectiveSpace k n)
    (hb : b ≫ₘ projectiveMap k n = Spec.map (CommRingCat.ofHom (algebraMap k E)))
    {i : Fin (n+1)} (h : ⊤ ≤ b ⁻¹ᵁ window k i) (v : Fin (n+1) → E)
    (hi : v i = 1) (ev : ∀ l, atPoint b _ h (ratio k i l) = v l)
    (gen : IsFractionRing (Algebra.adjoin k (Set.range v)) E) :
    Flat b.toImage ∧ IsPreimmersion b.toImage := by
  let t := genericPoint (Spec (.of E))
  have into : 𝟙 (projectiveSpace k n) (b.imageι (b.toImage t)) ∈ window k i := by
    change (b.toImage ≫ₘ b.imageι) t ∈ window k i
    rw [Scheme.Hom.toImage_imageι]
    exact h (show t ∈ (⊤ : (Spec (.of E)).Opens) from trivial)
  have q := projective_image (IsPullback.of_id_snd (f:=projectiveMap k n))
    (isAffineOpen_top _) b (by simpa using hb) (i:=i) (by simpa using h) v
    (by simpa using ev) i (b.toImage t) trivial into
  let := (scalar (b.imageι ≫ₘ 𝟙 _ ≫ₘ projectiveMap k n)
    (b.imageι ⁻¹ᵁ (projectiveMap k n ⁻¹ᵁ ⊤ ⊓ 𝟙 (projectiveSpace k n) ⁻¹ᵁ window k i))).toAlgebra
  obtain ⟨_,hu,hs,hb',a,ha,hinj,hr⟩ := q
  apply fractional_point _ _ hu hb' (by rw [← ha]; exact hinj)
  intro z
  obtain ⟨x,y,_,e⟩ := IsFractionRing.div_surjective (Algebra.adjoin k (Set.range v)) z
  have mem (w : Algebra.adjoin k (Set.range v)) : w.val ∈ a.range := by
    rw [hr]
    simp only [hi,div_one]
    exact Algebra.adjoin_mono Set.subset_union_right w.property
  obtain ⟨u,r⟩ := mem x
  obtain ⟨w,s⟩ := mem y
  refine ⟨u,w,?_⟩
  rw [← ha,AlgHom.toRingHom_eq_coe]
  exact e.symm.trans (congrArg₂ (· / ·) r.symm s.symm)

#print axioms row_fraction
end H4.Stacks433.Eq10
end
