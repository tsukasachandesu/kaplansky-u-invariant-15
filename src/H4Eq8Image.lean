import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Algebra.Category.Ring.Constructions

/-! # Computing image-chart rings inside a specified field

Adapted from the pushout argument of `BlowUps.StandardCharts.gen_of` in gln.
Both factors can be nonaffine: only the chosen opens and the base are affine.
The field-valued point need not be proper or induce an isomorphism on stalks.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace H4.LM.Corrected.Pencil.ImageChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {X Y S P B : Scheme.{0}} {f : Y ⟶ S} {g : Y ⟶ P} {a : S ⟶ B} {b : P ⟶ B}
  {U : S.Opens} {D : P.Opens} {V : Y.Opens}

theorem affine [IsAffine B] (h : IsPullback f g a b) (hu : IsAffineOpen U) (hd : IsAffineOpen D)
    (hv : V = f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ D) : IsAffineOpen V := by
  have : IsAffine _ := hu
  have : IsAffine _ := hd
  have : IsAffine _ := isAffineOpen_top B
  exact .of_isIso (Scheme.Hom.isPullback_resLE h (US := ⊤) (UT := D) (UX := U)
    le_top le_top hv).isoPullback.hom

private theorem mapped {A R : Type} [CommRing A] [CommRing R] (m : A →+* R) {s : Set A} {T : Subring R}
    {z : A} (hz : z ∈ Subring.closure s) (h : ∀ a ∈ s, m a ∈ T) : m z ∈ T :=
  (Subring.closure_le (t := T.comap m)).2 h hz

theorem generate [IsAffine B] (h : IsPullback f g a b) (hu : IsAffineOpen U) (hd : IsAffineOpen D)
    (hv : V = f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ D) (i : X ⟶ Y) [IsClosedImmersion i] :
    Subring.closure (Set.range ((i ≫ f).appLE U (i ⁻¹ᵁ V) (by subst V; exact fun _ hx => hx.1)).hom ∪
      Set.range ((i ≫ g).appLE D (i ⁻¹ᵁ V) (by subst V; exact fun _ hx => hx.2)).hom) = ⊤ := by
  have H := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    ((isIso_pushoutSection_iff h (US := ⊤) (UT := D) (UX := U) le_top le_top hv).1
      (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) hd hu))
  refine top_le_iff.1 fun z _ => ?_
  obtain ⟨w, rfl⟩ := i.app_surjective _ (affine h hu hd hv) z
  refine mapped (i.app _).hom (H.ge (Subring.mem_top w)) ?_
  rintro _ (⟨r,rfl⟩ | ⟨r,rfl⟩)
  · refine Subring.subset_closure (Or.inl ⟨r,?_⟩)
    rw [Scheme.Hom.app_eq_appLE]
    exact congr($(Scheme.Hom.appLE_comp_appLE i f U V _ (by rw [hv]; exact inf_le_left) le_rfl).hom r).symm
  · refine Subring.subset_closure (Or.inr ⟨r,?_⟩)
    rw [Scheme.Hom.app_eq_appLE]
    exact congr($(Scheme.Hom.appLE_comp_appLE i g D V _ (by rw [hv]; exact inf_le_right) le_rfl).hom r).symm

open MvPolynomial
variable {k L ι : Type} [Field k] [Field L] [Algebra k L]

theorem evaluated {R A T : Type} [CommRing R] [CommRing A] [CommRing T] [Algebra k R]
    (e : R →ₐ[k] L) (l : A →+* R) (r : T →+* R)
    (gen : Subring.closure (Set.range l ∪ Set.range r) = ⊤)
    (c : k →+* T) (q : ι → T) (hq : Function.Surjective (eval₂Hom c q))
    (hc : ∀ a, e (r (c a)) = algebraMap k L a) :
    e.range = Algebra.adjoin k (Set.range (fun a => e (l a)) ∪ Set.range (fun t => e (r (q t)))) := by
  let D := Algebra.adjoin k (Set.range (fun a => e (l a)) ∪ Set.range (fun t => e (r (q t))))
  have var (t : ι) : e (r (q t)) ∈ D := Algebra.subset_adjoin (Or.inr ⟨t,rfl⟩)
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    refine mapped e.toRingHom (T := D.toSubring) (gen.ge (Subring.mem_top x)) ?_
    rintro _ (⟨a,rfl⟩|⟨t,rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨a,rfl⟩)
    · obtain ⟨p,rfl⟩ := hq t
      change e (r ((eval₂Hom c q) p)) ∈ D
      induction p using MvPolynomial.induction_on with
      | C a => rw [eval₂Hom_C,hc]; exact D.algebraMap_mem a
      | add p q hp hq => rw [map_add,map_add,map_add]; exact add_mem hp hq
      | mul_X p t hp =>
        rw [map_mul,map_mul,map_mul]
        apply mul_mem hp
        rw [eval₂Hom_X']
        exact var t
  · apply Algebra.adjoin_le
    rintro _ (⟨a,rfl⟩|⟨t,rfl⟩)
    · exact ⟨l a,rfl⟩
    · exact ⟨r (q t),rfl⟩

noncomputable section

def atPoint (p : Spec (.of L) ⟶ Y) (V : Y.Opens) (hp : ⊤ ≤ p ⁻¹ᵁ V) : Γ(Y,V) →+* L :=
  (p.appLE V ⊤ hp ≫ (Scheme.ΓSpecIso (.of L)).hom).hom

theorem atPoint_comp (p : Spec (.of L) ⟶ Y) (f : Y ⟶ S) (e : V ≤ f ⁻¹ᵁ U)
    (hp : ⊤ ≤ p ⁻¹ᵁ V) (x : Γ(S,U)) :
    atPoint p V hp ((f.appLE U V e).hom x) = atPoint (p ≫ f) U
      (hp.trans ((TopologicalSpace.Opens.map p.base).monotone e)) x := by
  unfold atPoint
  rw [← Scheme.Hom.appLE_comp_appLE p f U V ⊤ e hp, Category.assoc]
  rfl

theorem on_image (p : Spec (.of L) ⟶ Y) (hv : IsAffineOpen V)
    (hp : ⊤ ≤ p.toImage ⁻¹ᵁ p.imageι ⁻¹ᵁ V) :
    Function.Injective (atPoint p.toImage _ hp) := by
  have hi : Function.Injective (p.toImage.appLE (p.imageι ⁻¹ᵁ V) ⊤ hp).hom := by
    rw [p.toImage.appLE_congr hp rfl (top_unique hp).symm (fun t => Function.Injective t.hom)]
    rw [Scheme.Hom.appLE_eq_app]
    exact p.toImage_app_injective ⟨V,hv⟩
  exact (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.injective.comp hi

theorem value_restrict (p : Spec (.of L) ⟶ Y) (f : Y ⟶ S) (e : V ≤ f ⁻¹ᵁ U)
    (hp : ⊤ ≤ p.toImage ⁻¹ᵁ p.imageι ⁻¹ᵁ V) (hf : ⊤ ≤ (p ≫ f) ⁻¹ᵁ U) (x : Γ(S,U)) :
    atPoint p.toImage _ hp (((p.imageι ≫ f).appLE U (p.imageι ⁻¹ᵁ V)
      ((TopologicalSpace.Opens.map p.imageι.base).monotone e)).hom x) = atPoint (p ≫ f) U hf x := by
  refine (atPoint_comp p.toImage (p.imageι ≫ f) (V := p.imageι ⁻¹ᵁ V) (U := U)
    ((TopologicalSpace.Opens.map p.imageι.base).monotone e) hp x).trans ?_
  simp only [Scheme.Hom.toImage_imageι_assoc]

theorem covers (hv : V = f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ D) (p : Spec (.of L) ⟶ Y)
    (hf : ⊤ ≤ (p ≫ f) ⁻¹ᵁ U) (hg : ⊤ ≤ (p ≫ g) ⁻¹ᵁ D) :
    ⊤ ≤ p.toImage ⁻¹ᵁ p.imageι ⁻¹ᵁ V := by
  rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toImage_imageι, hv]
  exact fun _ hx => ⟨hf hx,hg hx⟩

/-- For a chart of the second factor generated by `q`, the actual ring of the
scheme-theoretic image embeds into `L` with exactly the indicated generators. -/
theorem image_range [IsAffine B] (h : IsPullback f g a b) (hu : IsAffineOpen U) (hd : IsAffineOpen D)
    (hv : V = f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ D) (p : Spec (.of L) ⟶ Y)
    (hf : ⊤ ≤ (p ≫ f) ⁻¹ᵁ U) (hg : ⊤ ≤ (p ≫ g) ⁻¹ᵁ D)
    (c : k →+* Γ(P,D)) (q : ι → Γ(P,D)) (hq : Function.Surjective (eval₂Hom c q))
    (hc : ∀ a, atPoint (p ≫ g) D hg (c a) = algebraMap k L a) :
    letI := (((p.imageι ≫ g).appLE D (p.imageι ⁻¹ᵁ V) (by subst V; exact fun _ hx => hx.2)).hom.comp c).toAlgebra
    ∃ e : Γ(p.image, p.imageι ⁻¹ᵁ V) →ₐ[k] L, e.toRingHom = atPoint p.toImage _ (covers hv p hf hg) ∧
      Function.Injective e ∧ e.range = Algebra.adjoin k (Set.range (atPoint (p ≫ f) U hf) ∪
        Set.range (fun t => atPoint (p ≫ g) D hg (q t))) := by
  have hp := covers hv p hf hg
  let := (((p.imageι ≫ g).appLE D (p.imageι ⁻¹ᵁ V) (by subst V; exact fun _ hx => hx.2)).hom.comp c).toAlgebra
  let l := ((p.imageι ≫ f).appLE U (p.imageι ⁻¹ᵁ V) (by subst V; exact fun _ hx => hx.1)).hom
  let r := ((p.imageι ≫ g).appLE D (p.imageι ⁻¹ᵁ V) (by subst V; exact fun _ hx => hx.2)).hom
  have left (x : Γ(S,U)) : atPoint p.toImage _ hp (l x) = atPoint (p ≫ f) U hf x :=
    value_restrict p f (by rw [hv]; exact inf_le_left) hp hf x
  have right (x : Γ(P,D)) : atPoint p.toImage _ hp (r x) = atPoint (p ≫ g) D hg x :=
    value_restrict p g (by rw [hv]; exact inf_le_right) hp hg x
  let e : Γ(p.image, p.imageι ⁻¹ᵁ V) →ₐ[k] L :=
    { atPoint p.toImage _ hp with commutes' := fun a => (right (c a)).trans (hc a) }
  refine ⟨e,rfl,on_image p (affine h hu hd hv) hp,?_⟩
  have eq := evaluated e l r (generate h hu hd hv p.imageι) c q hq (fun a => (right (c a)).trans (hc a))
  refine eq.trans ?_
  congr 3
  · exact funext left
  · exact funext fun t => right (q t)

#print axioms affine
#print axioms generate
#print axioms evaluated
#print axioms atPoint_comp
#print axioms on_image
#print axioms image_range
end
end H4.LM.Corrected.Pencil.ImageChart
