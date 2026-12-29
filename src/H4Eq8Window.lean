import H4ProjectiveCharts
import H4Eq8SmoothBridge

/-! # Ratios on the actual standard opens of a relative projective image -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM
namespace H4.LM.Corrected.Pencil.ImageChart
open Segre ProjectiveBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {n : ℕ}

abbrev window (k : Type) [Field k] (i : Fin (n+1)) : (projectiveSpace k n).Opens :=
  (chart k i) ''ᵁ ⊤

abbrev chartRing (k : Type) [Field k] (i : Fin (n+1)) :
    Γ(projectiveSpace k n,window k i) ≅ CommRingCat.of (RingAt k i) :=
  (chart k i).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

def ratio (k : Type) [Field k] (i l : Fin (n+1)) : Γ(projectiveSpace k n,window k i) :=
  (chartRing k i).inv (variableAt k i l)

theorem chart_into (k : Type) [Field k] (i : Fin (n+1)) :
    ⊤ ≤ (chart k i) ⁻¹ᵁ window k i := by
  rw [window,Scheme.Hom.image_top_eq_opensRange,Scheme.Hom.preimage_opensRange]

theorem chartRing_hom (k : Type) [Field k] (i : Fin (n+1)) :
    (chartRing k i).hom = (chart k i).appLE _ _ (chart_into k i) ≫ₘ (Scheme.ΓSpecIso _).hom := by
  rw [chartRing,Iso.trans_hom,Scheme.Hom.appIso_hom]
  rfl

theorem chart_scalar (k : Type) [Field k] (i : Fin (n+1)) :
    (chartRing k i).hom.hom.comp (scalar (projectiveMap k n) (window k i)) =
      algebraMapAway k n (MvPolynomial.X i) := by
  rw [chartRing_hom]
  change (Scheme.ΓSpecIso (.of (RingAt k i))).hom.hom.comp
    (((chart k i).appLE _ _ (chart_into k i)).hom.comp (scalar (projectiveMap k n) (window k i))) = _
  rw [scalar_comp,chart_base]
  let φ := CommRingCat.ofHom (algebraMapAway k n (MvPolynomial.X i))
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ₘ (Spec.map φ).appTop ≫ₘ (Scheme.ΓSpecIso _).hom).hom = _
  rw [Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]
  rfl

theorem ratio_generate (k : Type) [Field k] (i : Fin (n+1)) :
    Function.Surjective (MvPolynomial.eval₂Hom (scalar (projectiveMap k n) (window k i))
      (ratio k i)) := by
  let e := chartRing k i
  have he : e.hom.hom.comp (MvPolynomial.eval₂Hom (scalar (projectiveMap k n) (window k i))
      (ratio k i)) = dehomogenize k n (X_mem_totalDegreeGrading_one k n i) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,MvPolynomial.eval₂Hom_C]
      exact DFunLike.congr_fun (chart_scalar k i) a |>.trans (by simp [dehomogenize])
    · intro l
      rw [RingHom.comp_apply,MvPolynomial.eval₂Hom_X']
      simp [e,ratio,variableAt,dehomogenize]
  intro x
  obtain ⟨p,hp⟩ := dehomogenize_surjective k n (X_mem_totalDegreeGrading_one k n i) (e.hom x)
  exact ⟨p,e.commRingCatIsoToRingEquiv.injective ((DFunLike.congr_fun he p).trans hp)⟩

theorem ratio_read {i : Fin (n+1)} {T : Scheme.{0}} (f : T ⟶ Spec (.of (RingAt k i)))
    (hf : ⊤ ≤ (f ≫ₘ chart k i) ⁻¹ᵁ window k i) (l : Fin (n+1)) :
    ((f ≫ₘ chart k i).appLE _ _ hf).hom (ratio k i l) = coord f l := by
  have eq : (chart k i).appLE _ _ (chart_into k i) =
      (chartRing k i).hom ≫ₘ (Scheme.ΓSpecIso _).inv := by
    rw [chartRing_hom,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [← Scheme.Hom.appLE_comp_appLE f (chart k i) _ ⊤ ⊤ (chart_into k i) le_top,eq,
    Category.assoc]
  rw [show f.appLE ⊤ ⊤ le_top = f.appTop from f.appLE_eq_app (U := ⊤)]
  change ((Scheme.ΓSpecIso _).inv ≫ₘ f.appTop).hom
    ((chartRing k i).hom.hom ((chartRing k i).inv.hom (variableAt k i l))) = _
  exact congrArg ((Scheme.ΓSpecIso _).inv ≫ₘ f.appTop).hom (CommRingCat.hom_inv_apply _ _)

theorem row_point {i : Fin (n+1)} (s : Spec (.of L) ⟶ Spec (.of k)) (p : Fin (n+1) → L)
    (hi : p i = 1) : ∃ y : Spec (.of L) ⟶ projectiveSpace k n,
      y ≫ₘ projectiveMap k n = s ∧ ∃ h : ⊤ ≤ y ⁻¹ᵁ window k i,
        ∀ l, atPoint y _ h (ratio k i l) = p l := by
  let u := fun l => (Scheme.ΓSpecIso (.of L)).inv (p l)
  have hu : u i = 1 := by simp [u,hi]
  let f := make s u hu
  have h : ⊤ ≤ (f ≫ₘ chart k i) ⁻¹ᵁ window k i := by
    rw [Scheme.Hom.comp_preimage,window,Scheme.Hom.image_top_eq_opensRange,
      Scheme.Hom.preimage_opensRange,Scheme.Hom.preimage_top]
  refine ⟨f ≫ₘ chart k i,?_,h,fun l => ?_⟩
  · rw [Category.assoc]; exact make_base s u hu
  · change (Scheme.ΓSpecIso (.of L)).hom.hom (((f ≫ₘ chart k i).appLE _ _ h).hom (ratio k i l)) = _
    rw [ratio_read,show f = make s u hu from rfl,coord_make]
    exact (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.apply_symm_apply _

theorem ratio_change (y : Spec (.of L) ⟶ projectiveSpace k n) (i j : Fin (n+1))
    (hi : ⊤ ≤ y ⁻¹ᵁ window k i) (hj : ⊤ ≤ y ⁻¹ᵁ window k j) :
    atPoint y _ hi (ratio k i j) ≠ 0 ∧ ∀ l,
      atPoint y _ hj (ratio k j l) = atPoint y _ hi (ratio k i l) / atPoint y _ hi (ratio k i j) := by
  have lift (a : Fin (n+1)) (ha : ⊤ ≤ y ⁻¹ᵁ window k a) :
      ∃ f : Spec (.of L) ⟶ Spec (.of (RingAt k a)), f ≫ₘ chart k a = y ∧
        ∀ l, atPoint y _ ha (ratio k a l) = (Scheme.ΓSpecIso (.of L)).hom.hom (coord f l) := by
    have inc : Set.range y ⊆ Set.range (chart k a) := by
      rw [window,Scheme.Hom.image_top_eq_opensRange] at ha
      rintro _ ⟨t,rfl⟩
      exact ha (show t ∈ (⊤ : (Spec (.of L)).Opens) from trivial)
    obtain ⟨g,hg⟩ : ∃ g, g ≫ₘ chart k a = y := ⟨_,IsOpenImmersion.lift_fac _ _ inc⟩
    refine ⟨g,hg,?_⟩
    subst y
    intro l
    exact congrArg (Scheme.ΓSpecIso (.of L)).hom.hom (ratio_read g ha l)
  obtain ⟨f,hf,ef⟩ := lift i hi
  obtain ⟨g,hg,eg⟩ := lift j hj
  have mul (l : Fin (n+1)) : atPoint y _ hi (ratio k i l) =
      atPoint y _ hi (ratio k i j) * atPoint y _ hj (ratio k j l) := by
    rw [ef,ef,eg,← map_mul,← transition f g (hf.trans hg.symm)]
  have ne : atPoint y _ hi (ratio k i j) ≠ 0 := by
    intro h
    have e := mul i
    rw [h,zero_mul,ef,coord_self,map_one] at e
    exact one_ne_zero e
  exact ⟨ne,fun l => (eq_div_iff ne).mpr ((mul_comm _ _).trans (mul l).symm)⟩

theorem image_enters {X : Scheme.{0}} (p : Spec (.of L) ⟶ X) (D : X.Opens)
    (z : p.image) (hz : p.imageι z ∈ D) : ⊤ ≤ p ⁻¹ᵁ D := by
  obtain ⟨t,ht⟩ := p.toImage.denseRange.exists_mem_open (p.imageι ⁻¹ᵁ D).isOpen ⟨z,hz⟩
  change t ∈ p.toImage ⁻¹ᵁ p.imageι ⁻¹ᵁ D at ht
  rw [← Scheme.Hom.comp_preimage,Scheme.Hom.toImage_imageι] at ht
  intro u _
  exact (Subsingleton.elim t u) ▸ ht

/-- A point of the image in the chosen product open suffices. The pivot
may differ from the one used to prescribe the row. -/
theorem projective_image [Algebra k L] {S Y : Scheme.{0}} {f : Y ⟶ S}
    {g : Y ⟶ projectiveSpace k n} {a : S ⟶ Spec (.of k)}
    (h : IsPullback f g a (projectiveMap k n)) {U : S.Opens} (hu : IsAffineOpen U)
    (p : Spec (.of L) ⟶ Y) (eq : (p ≫ₘ g) ≫ₘ projectiveMap k n =
      Spec.map (CommRingCat.ofHom (algebraMap k L)))
    {i : Fin (n+1)} (hi : ⊤ ≤ (p ≫ₘ g) ⁻¹ᵁ window k i) (v : Fin (n+1) → L)
    (ev : ∀ l, atPoint (p ≫ₘ g) _ hi (ratio k i l) = v l)
    (j : Fin (n+1)) (z : p.image) (hz : f (p.imageι z) ∈ U)
    (hj : g (p.imageι z) ∈ window k j) :
    let V := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k j
    let W := p.imageι ⁻¹ᵁ V
    letI := (scalar (p.imageι ≫ₘ g ≫ₘ projectiveMap k n) W).toAlgebra
    v j ≠ 0 ∧ IsAffineOpen W ∧ ∃ (hf : ⊤ ≤ (p ≫ₘ f) ⁻¹ᵁ U) (hp : ⊤ ≤ p.toImage ⁻¹ᵁ W)
      (e : Γ(p.image,W) →ₐ[k] L), e.toRingHom = atPoint p.toImage _ hp ∧ Function.Injective e ∧
      e.range = Algebra.adjoin k (Set.range (atPoint (p ≫ₘ f) U hf) ∪ Set.range (fun l => v l / v j)) := by
  have hf : ⊤ ≤ (p ≫ₘ f) ⁻¹ᵁ U := image_enters p (f ⁻¹ᵁ U) z hz
  have hg : ⊤ ≤ (p ≫ₘ g) ⁻¹ᵁ window k j := image_enters p (g ⁻¹ᵁ window k j) z hj
  obtain ⟨hne,hval⟩ := ratio_change _ i j hi hg
  simp only [ev] at hne hval
  obtain ⟨ha,e,ee,inj,gen⟩ := image_chart h hu ((isAffineOpen_top _).image_of_isOpenImmersion
    (chart k j)) rfl p hf hg eq (ratio k j) (ratio_generate k j)
  refine ⟨hne,ha,hf,_,e,ee,inj,?_⟩
  simp only [hval] at gen
  exact gen

#print axioms ratio_generate
#print axioms row_point
#print axioms ratio_change
#print axioms image_enters
#print axioms projective_image
end H4.LM.Corrected.Pencil.ImageChart
end
