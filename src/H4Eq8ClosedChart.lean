import H4Eq8Cartier

/-! # Evaluation on a given relative closed immersion

A dominant field point need not be surjective on stalks. Compute the chart
inside that same field, even when the map to the base is not dominant.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

theorem smooth_subscheme (q : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    (h : ∀ z : X, ∃ (V : X.Opens) (_ : z ∈ V) (hv : IsAffineOpen V),
      letI := (scalar q V).toAlgebra
      Algebra.Smooth k (Γ(X,V) ⧸ I.ideal ⟨V,hv⟩)) : Smooth (I.subschemeι ≫ₘ q) := by
  apply smooth_cover
  intro z
  obtain ⟨V,hz,hv,sm⟩ := h (I.subschemeι z)
  refine ⟨_,hz,hv.preimage I.subschemeι,?_⟩
  let := (scalar q V).toAlgebra
  let := (scalar (I.subschemeι ≫ₘ q) (I.subschemeι ⁻¹ᵁ V)).toAlgebra
  let f : Γ(X,V) →ₐ[k] Γ(I.subscheme,I.subschemeι ⁻¹ᵁ V) :=
    { (I.subschemeι.app V).hom with
      commutes' := by
        intro x
        rw [Scheme.Hom.app_eq_appLE]
        exact congr($(scalar_comp q V I.subschemeι _ le_rfl) x) }
  have sur : Function.Surjective f := I.subschemeι_app_surjective ⟨V,hv⟩
  have ker : RingHom.ker f = I.ideal ⟨V,hv⟩ := I.ker_subschemeι_app ⟨V,hv⟩
  exact Algebra.Smooth.of_equiv ((Ideal.quotientEquivAlgOfEq k ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective sur))

theorem point_injective [IsIntegral X] (u : Spec (.of L) ⟶ X)
    (hu : ∀ t, u t = genericPoint X) {V : X.Opens} (hv : IsAffineOpen V)
    (h : ⊤ ≤ u ⁻¹ᵁ V) : Function.Injective (atPoint u V h) := by
  let t := IsLocalRing.closedPoint L
  have hm : u t ∈ V := h (show t ∈ (⊤ : (Spec (.of L)).Opens) from trivial)
  have hi : ∀ (A : (Spec (.of L)).affineOpens) (B : X.affineOpens), Nonempty A.1 →
      Nonempty B.1 → ∀ (e : A.1 ≤ u ⁻¹ᵁ B.1), Function.Injective (u.appLE B.1 A.1 e) :=
    ((tfae_isDominant_of_isIntegral u).out 1 3).mp (hu _)
  exact (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.injective.comp
    (hi ⟨⊤,isAffineOpen_top _⟩ ⟨V,hv⟩ ⟨⟨t,trivial⟩⟩ ⟨⟨_,hm⟩⟩ h)

theorem fixed_values [Algebra k L] (ρ : L →ₐ[k] L) (x : Spec (.of L) ⟶ X)
    (hx : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ₘ x = x) {U : X.Opens}
    (h : ⊤ ≤ x ⁻¹ᵁ U) : ∀ s ∈ Set.range (atPoint x U h), ρ s = s := by
  rintro _ ⟨t,rfl⟩
  let f := CommRingCat.ofHom ρ.toRingHom
  have eq := atPoint_comp (Spec.map f) x h
    (show ⊤ ≤ Spec.map f ⁻¹ᵁ ⊤ from le_top) t
  simp only [show Spec.map f ≫ₘ x = x from hx] at eq
  refine Eq.trans ?_ eq
  change ((x.appLE _ _ h ≫ₘ (Scheme.ΓSpecIso _).hom) ≫ₘ f).hom t =
    (x.appLE _ _ h ≫ₘ (Spec.map f).appTop ≫ₘ (Scheme.ΓSpecIso _).hom).hom t
  rw [Category.assoc,Scheme.ΓSpecIso_naturality]

theorem closed_affine {a : S ⟶ Spec (.of k)} (f : X ⟶ S) (g : X ⟶ projectiveSpace k n)
    (e : f ≫ₘ a = g ≫ₘ projectiveMap k n) (hc : IsClosedImmersion (pullback.lift f g e))
    {U : S.Opens} (hu : IsAffineOpen U) (j : Fin (n+1)) :
    let W := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k j
    IsAffineOpen W ∧ Subring.closure (Set.range (f.appLE U W inf_le_left).hom ∪
      Set.range (g.appLE _ W inf_le_right).hom) = ⊤ := by
  let V := pullback.fst a (projectiveMap k n) ⁻¹ᵁ U ⊓ pullback.snd a (projectiveMap k n) ⁻¹ᵁ window k j
  have hd : IsAffineOpen (window k j) := (isAffineOpen_top _).image_of_isOpenImmersion (chart k j)
  have pb := IsPullback.of_hasPullback a (projectiveMap k n)
  have hv := ImageChart.affine pb hu hd (V := V) rfl
  have gen := ImageChart.generate pb hu hd (V := V) rfl (pullback.lift f g e)
  have aff := hv.preimage (pullback.lift f g e)
  let C (l : X ⟶ S) (r : X ⟶ projectiveSpace k n) : Prop :=
    let W := l ⁻¹ᵁ U ⊓ r ⁻¹ᵁ window k j
    IsAffineOpen W ∧ Subring.closure (Set.range (l.appLE U W inf_le_left).hom ∪
      Set.range (r.appLE _ W inf_le_right).hom) = ⊤
  have t : C (pullback.lift f g e ≫ₘ pullback.fst _ _) (pullback.lift f g e ≫ₘ pullback.snd _ _) :=
    ⟨aff,gen⟩
  rw [pullback.lift_fst,pullback.lift_snd] at t
  exact t

/-- Projective ratios in all charts containing the field point. -/
def Reads (v : Fin (n+1) → L) (y : Spec (.of L) ⟶ projectiveSpace k n) : Prop :=
  ∀ i : Fin (n+1), ∀ h : ⊤ ≤ y ⁻¹ᵁ window k i, v i ≠ 0 ∧
    ∀ j, atPoint y _ h (ImageChart.ratio k i j) = v j / v i

theorem reads_of_pivot {v : Fin (n+1) → L} (y : Spec (.of L) ⟶ projectiveSpace k n)
    (i : Fin (n+1)) (h : ⊤ ≤ y ⁻¹ᵁ window k i)
    (e : ∀ l, atPoint y _ h (ImageChart.ratio k i l) = v l) : Reads v y := by
  intro j hj
  simpa only [e] using ratio_change y i j h hj

variable [Algebra k L]

theorem closed_chart [IsIntegral X] {a : S ⟶ Spec (.of k)} (f : X ⟶ S)
    (g : X ⟶ projectiveSpace k n) (e : f ≫ₘ a = g ≫ₘ projectiveMap k n)
    (hc : IsClosedImmersion (pullback.lift f g e)) (x : Spec (.of L) ⟶ X)
    (hx : ∀ t, x t = genericPoint X)
    (ex : x ≫ₘ f ≫ₘ a = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    {v : Fin (n+1) → L} (row : Reads v (x ≫ₘ g)) {U : S.Opens} (hu : IsAffineOpen U)
    (j : Fin (n+1)) (z : X) (hz : z ∈ f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k j) :
    let W := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k j
    letI := (scalar (f ≫ₘ a) W).toAlgebra
    v j ≠ 0 ∧ IsAffineOpen W ∧ ∃ (hf : ⊤ ≤ (x ≫ₘ f) ⁻¹ᵁ U) (hp : ⊤ ≤ x ⁻¹ᵁ W)
      (i : Γ(X,W) →ₐ[k] L), i.toRingHom = atPoint x _ hp ∧ Function.Injective i ∧
      (∀ l, i ((g.appLE _ W inf_le_right).hom (ImageChart.ratio k j l)) = v l / v j) ∧
      i.range = Algebra.adjoin k (Set.range (atPoint (x ≫ₘ f) U hf) ∪ Set.range (fun l => v l / v j)) := by
  intro W
  let := (scalar (f ≫ₘ a) W).toAlgebra
  have hp : ⊤ ≤ x ⁻¹ᵁ W := fun t _ => by
    change x t ∈ W
    rw [hx]
    exact (genericPoint_specializes z).mem_open W.isOpen hz
  have hf : ⊤ ≤ (x ≫ₘ f) ⁻¹ᵁ U := fun _ ht => (hp ht).1
  have hg : ⊤ ≤ (x ≫ₘ g) ⁻¹ᵁ window k j := fun _ ht => (hp ht).2
  obtain ⟨hv,eq⟩ := row j hg
  obtain ⟨hw,gen⟩ := closed_affine f g e hc hu j
  let i : Γ(X,W) →ₐ[k] L := { atPoint x _ hp with commutes' := scalar_value _ _ _ hp ex }
  let l := (f.appLE U W inf_le_left).hom
  let r := (g.appLE (window k j) W inf_le_right).hom
  have left (s : Γ(S,U)) : i (l s) = atPoint (x ≫ₘ f) U hf s := atPoint_comp x f inf_le_left hp s
  have right (s : Γ(projectiveSpace k n,window k j)) : i (r s) = atPoint (x ≫ₘ g) _ hg s :=
    atPoint_comp x g inf_le_right hp s
  have vals (t) := (right (ImageChart.ratio k j t)).trans (eq t)
  refine ⟨hv,hw,hf,hp,i,rfl,point_injective x hx hw hp,vals,?_⟩
  have comm : (x ≫ₘ g) ≫ₘ projectiveMap k n = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [Category.assoc,← e,ex]
  refine (evaluated i l r gen _ _ (ratio_generate k j) (fun t =>
    (right _).trans (scalar_value _ _ _ hg comm t))).trans ?_
  congr 3
  · exact funext left
  · exact funext vals

#print axioms smooth_subscheme
#print axioms point_injective
#print axioms fixed_values
#print axioms closed_affine
#print axioms reads_of_pivot
#print axioms closed_chart
end H4.LM.Corrected.Pencil.Diagonal
end
