import H4Eq8AlgebraicRows

/-! # Actual ideal sheaves on the two standard opens of a projective line

Use the surjection from the polynomial ring to the sections of the product
open. Mapping the kernel through this surjection keeps its multiplicities.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM Polynomial
namespace H4.LM.Corrected.Pencil.ImageChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {S Y : Scheme.{0}} {f : Y ⟶ S}
    {g : Y ⟶ projectiveSpace k 1} {a : S ⟶ Spec (.of k)}
    {i j : Fin 2} {U : S.Opens} {V : Y.Opens}

theorem kernel_at (p : Spec (.of L) ⟶ Y) (hv : IsAffineOpen V) (hp : ⊤ ≤ p ⁻¹ᵁ V) :
    p.ker.ideal ⟨V,hv⟩ = RingHom.ker (atPoint p V hp) := by
  rw [Scheme.Hom.ker_apply]
  let r := (Spec (.of L)).presheaf.map (homOfLE hp).op ≫ₘ (Scheme.ΓSpecIso _).hom
  have : IsIso (homOfLE hp) := by
    exact ⟨homOfLE le_top,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  have : IsIso r := by unfold r; infer_instance
  exact (RingHom.ker_comp_of_injective (p.app V).hom
    (f := r.hom) (asIso r).commRingCatIsoToRingEquiv.injective).symm

attribute [local instance] MvPolynomial.gradedAlgebra

theorem ratio_self (k : Type) [Field k] (i : Fin 2) : ratio k i i = 1 := by
  have he : Segre.variableAt k i i = 1 := by
    simpa [ProjectiveBaseChange.dehomogenize,Segre.variableAt] using
      ProjectiveBaseChange.dehomogenize_self k 1 (ProjectiveBaseChange.X_mem_totalDegreeGrading_one k 1 i)
  rw [ratio,he,map_one]

theorem line_generate (h : IsPullback f g a (projectiveMap k 1))
    (hu : IsAffineOpen U) (hv : V = f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k i) (ne : i ≠ j) :
    let l := (f.appLE U V (by rw [hv];exact inf_le_left)).hom
    let r := (g.appLE (window k i) V (by rw [hv];exact inf_le_right)).hom
    Function.Surjective (eval₂RingHom l (r (ratio k i j))) := by
  intro l r
  have hd : IsAffineOpen (window k i) := (isAffineOpen_top _).image_of_isOpenImmersion _
  have gen : Subring.closure (Set.range l ∪ Set.range r) = ⊤ :=
    CommRingCat.closure_range_union_range_eq_top_of_isPushout
      ((isIso_pushoutSection_iff h (US := ⊤) (UT := window k i) (UX := U) le_top le_top hv).1
        (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) hd hu))
  let d := eval₂RingHom l (r (ratio k i j))
  have left (x) : l x ∈ d.range := ⟨C x,eval₂_C _ _⟩
  have sc : r.comp (scalar (projectiveMap k 1) (window k i)) = l.comp (scalar a U) := by
    unfold l r
    rw [scalar_comp,scalar_comp,h.w]
  intro x
  change x ∈ d.range
  refine (Subring.closure_le (t := d.range)).mpr ?_ (gen.ge (Subring.mem_top x))
  rintro _ (⟨b,rfl⟩|⟨c,rfl⟩)
  · exact left b
  obtain ⟨p,rfl⟩ := ratio_generate k i c
  induction p using MvPolynomial.induction_on with
  | C b =>
    rw [MvPolynomial.eval₂Hom_C,show r _ = l (scalar a U b) from DFunLike.congr_fun sc b]
    exact left _
  | add p q hp hq => rw [map_add,map_add]; exact add_mem hp hq
  | mul_X p t hp =>
    rw [map_mul,map_mul,MvPolynomial.eval₂Hom_X']
    apply mul_mem hp
    rcases (show t = i ∨ t = j by omega) with rfl|rfl
    · rw [ratio_self,map_one]; exact one_mem _
    · exact ⟨X,eval₂_X _ _⟩

theorem line_ideal (h : IsPullback f g a (projectiveMap k 1))
    (hu : IsAffineOpen U) (hv : V = f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k i) (ne : i ≠ j)
    (p : Spec (.of L) ⟶ Y) (hf : ⊤ ≤ (p ≫ₘ f) ⁻¹ᵁ U) (hg : ⊤ ≤ (p ≫ₘ g) ⁻¹ᵁ window k i)
    {F : Polynomial Γ(S,U)}
    (eq : Equation.Defines (atPoint (p ≫ₘ f) U hf) (atPoint (p ≫ₘ g) _ hg (ratio k i j)) F) :
    let l := (f.appLE U V (by rw [hv];exact inf_le_left)).hom
    let r := (g.appLE (window k i) V (by rw [hv];exact inf_le_right)).hom
    let hw := affine h hu ((isAffineOpen_top _).image_of_isOpenImmersion (Segre.chart k i)) hv
    p.ker.ideal ⟨V,hw⟩ = Ideal.span {eval₂ l (r (ratio k i j)) F} := by
  intro l r hw
  have hp : ⊤ ≤ p ⁻¹ᵁ V := by rw [hv]; exact fun _ ht => ⟨hf ht,hg ht⟩
  let d := eval₂RingHom l (r (ratio k i j))
  have e : (atPoint p V hp).comp d =
      eval₂RingHom (atPoint (p ≫ₘ f) U hf) (atPoint (p ≫ₘ g) _ hg (ratio k i j)) := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,show d (C c) = l c from eval₂_C _ _]
      exact (atPoint_comp p f (U := U) (by rw [hv]; exact inf_le_left) hp c).trans (eval₂_C _ _).symm
    · rw [RingHom.comp_apply,show d X = r (ratio k i j) from eval₂_X _ _]
      exact (atPoint_comp p g (U := window k i) (by rw [hv]; exact inf_le_right) hp
        (ratio k i j)).trans (eval₂_X _ _).symm
  have hd : Ideal.comap d (RingHom.ker (atPoint p V hp)) = Ideal.span {F} := by
    change RingHom.ker ((atPoint p V hp).comp d) = _
    rw [e]; exact eq
  rw [kernel_at p hw hp]
  rw [← Ideal.map_comap_of_surjective d (line_generate h hu hv ne) (RingHom.ker (atPoint p V hp)),
    hd,Ideal.map_span,Set.image_singleton]
  rfl

theorem enters_of_ne (y : Spec (.of L) ⟶ projectiveSpace k 1)
    (hi : ⊤ ≤ y ⁻¹ᵁ window k i) (hne : atPoint y _ hi (ratio k i j) ≠ 0) :
    ⊤ ≤ y ⁻¹ᵁ window k j := by
  have inc : Set.range y ⊆ Set.range (Segre.chart k i) := by
    rw [window,Scheme.Hom.image_top_eq_opensRange] at hi
    rintro _ ⟨t,rfl⟩
    exact hi (show t ∈ (⊤ : (Spec (.of L)).Opens) from trivial)
  obtain ⟨g,hg⟩ : ∃ g, g ≫ₘ Segre.chart k i = y := ⟨_,IsOpenImmersion.lift_fac _ _ inc⟩
  subst y
  have e := ratio_read g hi j
  have hu : IsUnit (Segre.coord g j) := by
    rw [← e]
    let b := (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv
    have hh := (isUnit_iff_ne_zero.mpr hne).map b.symm
    change IsUnit (b.symm (b _)) at hh
    rw [b.symm_apply_apply] at hh
    exact hh
  rw [window,Scheme.Hom.image_top_eq_opensRange,Segre.chart_preimage,Scheme.basicOpen_of_isUnit _ hu]

def PrincipalOn (p : Spec (.of L) ⟶ Y) (f : Y ⟶ S) (g : Y ⟶ projectiveSpace k 1)
    (U : S.Opens) (i j : Fin 2) (F : Polynomial Γ(S,U)) : Prop :=
  let V := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k i
  let l := (f.appLE U V inf_le_left).hom
  let r := (g.appLE (window k i) V inf_le_right).hom
  ∃ hv : IsAffineOpen V, p.ker.ideal ⟨V,hv⟩ = Ideal.span {eval₂ l (r (ratio k i j)) F}

theorem both_ideals (h : IsPullback f g a (projectiveMap k 1)) (hu : IsAffineOpen U)
    {K : Type} [Field K] (x : Spec (.of K) ⟶ S) (hx : ⊤ ≤ x ⁻¹ᵁ U) (φ : K →+* L)
    (p : Spec (.of L) ⟶ Y) (hf : p ≫ₘ f = Spec.map (CommRingCat.ofHom φ) ≫ₘ x)
    (hg : ⊤ ≤ (p ≫ₘ g) ⁻¹ᵁ window k (0 : Fin 2))
    {z : L} (hz : atPoint (p ≫ₘ g) _ hg (ratio k (0 : Fin 2) 1) = z) (hne : z ≠ 0)
    {F G : Polynomial Γ(S,U)} (eq : Equation.Defines (φ.comp (atPoint x U hx)) z F)
    (inv : Equation.Defines (φ.comp (atPoint x U hx)) z⁻¹ G) :
    PrincipalOn p f g U 0 1 F ∧ PrincipalOn p f g U 1 0 G := by
  have hm : ⊤ ≤ (p ≫ₘ f) ⁻¹ᵁ U := by rw [hf]; exact fun _ _ => hx (by trivial)
  have base : atPoint (p ≫ₘ f) U hm = φ.comp (atPoint x U hx) := by
    ext c
    simp only [hf]
    exact value_map x φ hx _ c
  have ht := enters_of_ne _ hg (hz ▸ hne : atPoint (p ≫ₘ g) _ hg (ratio k (0 : Fin 2) 1) ≠ 0)
  have rev := (ratio_change _ _ _ hg ht).2 0
  rw [ratio_self,map_one,hz,one_div] at rev
  constructor
  · refine ⟨_,line_ideal h hu rfl (by decide : (0 : Fin 2) ≠ 1) p hm hg ?_⟩
    rw [base,hz]; exact eq
  · refine ⟨_,line_ideal h hu rfl (by decide : (1 : Fin 2) ≠ 0) p hm ht ?_⟩
    rw [base,rev]; exact inv

open Deformation Hironaka IntermediateField

/-- For an algebraic step, the integral image is cut out on both product
charts by the normalized row and its fixed-length reflection. -/
theorem algebraic_ideals [CharZero k] {K E : Type} [Field K] [Field E] [Algebra K E]
    {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    (T : Source p) (x : Spec (.of K) ⟶ T.Y) [SurjectiveOnStalks x] (d : ℤ)
    (hx : x (IsLocalRing.closedPoint K) = genericPoint T.Y)
    {c : E} (hc : _root_.IsIntegral K c) (hne : c ≠ 0) :
    let m := minpoly K c
    ∃ (A : Source p) (b : A.Y ⟶ projectiveSpace k m.natDegree) (y : Spec (.of K⟮c⟯) ⟶ total A),
      bareValue d A = bareValue d T ∧ b ≫ₘ projectiveMap k m.natDegree = A.f ≫ₘ p ∧
      SurjectiveOnStalks y.toImage ∧ IsIntegral y.image ∧ NonzeroOnComponents y.ker ∧
      y ≫ₘ (ambient A).f = Spec.map (CommRingCat.ofHom (algebraMap K K⟮c⟯)) ≫ₘ x ≫ₘ T.f ∧
      ∀ (l : Fin (m.natDegree+1)) (D : A.Y.Opens), IsAffineOpen D →
        ∀ e : D ≤ b ⁻¹ᵁ window k l, Nonempty D →
        let F := Equation.row fun t => (b.appLE _ D e).hom (ratio k l t)
        F.natDegree = m.natDegree ∧ F.coeff 0 ≠ 0 ∧
        PrincipalOn y (Deformation.down A) (param A) D 0 1 F ∧
        PrincipalOn y (Deformation.down A) (param A) D 1 0 (reflect m.natDegree F) := by
  intro m
  obtain ⟨A,u,b,y,_,_,eu,eq,eb,si,hi,hn,hy,⟨hg,hz⟩,chart⟩ := algebraic_rows T x d hx hc hne
  refine ⟨A,b,y,eq,eb,si,hi,hn,?_,?_⟩
  · change y ≫ₘ Deformation.down A ≫ₘ A.f = _
    rw [← Category.assoc,hy,Category.assoc,eu]
  intro l D hd e nd
  obtain ⟨hm,deg,nz,fin,rev⟩ := chart l D hd e nd
  have ne : AdjoinSimple.gen K c ≠ 0 := fun h => hne (congrArg K⟮c⟯.val h)
  exact ⟨deg,nz,both_ideals (IsPullback.of_hasPullback (A.f ≫ₘ p) (projectiveMap k 1))
    hd u hm _ y hy hg hz ne fin rev⟩

#print axioms kernel_at
#print axioms line_generate
#print axioms line_ideal
#print axioms enters_of_ne
#print axioms both_ideals
#print axioms algebraic_ideals
end H4.LM.Corrected.Pencil.ImageChart
end
