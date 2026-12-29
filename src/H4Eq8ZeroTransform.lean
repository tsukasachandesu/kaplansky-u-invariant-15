import H4Eq8ZeroCover
import H4Eq8CylinderInverse
import ResolutionCharZero.Charts.HypersurfaceRestrict

/-! # The total transform and the smooth neighbourhood of the specified zero fibre -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup Hironaka
open H4.LM H4.LM.ProjectiveIdeal H4.Work.T04.Hyperplane H4.Generic.Cycles
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P X Y T Q : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {V : Source p} {J : V.Y.IdealSheafData} {π : X ⟶ total V} {g : Y ⟶ V.Y}

/-- Divide the parameter on the affine chart of the actual blowup. -/
theorem zero_chart [IsAffine Q] [IsAffine T] (hb : IsBlowupAlongIdealSheaf π (centreIdeal V J))
    (hy : IsBlowupAlongIdealSheaf g J) [Smooth (g ≫ₘ V.f ≫ₘ p)]
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : i ≫ₘ π = g ≫ₘ zeroSection V)
    (j : Q ⟶ Y) [IsOpenImmersion j] (a : Γ(Q,⊤)) (ha : globalIdeal (J.comap (j ≫ₘ g)) = Ideal.span {a})
    (u : T ⟶ X) [IsOpenImmersion u] (l : T ⟶ Q) (hl : (u ≫ₘ π) ≫ₘ down V = l ≫ₘ j ≫ₘ g)
    (he : (centreIdeal V J).comap (u ≫ₘ π) = J.comap (l ≫ₘ j ≫ₘ g))
    (t : Γ(T,⊤)) (ht : Parameter (u ≫ₘ π) t) :
    Smooth (u ≫ₘ (π ≫ₘ (ambient V).f) ≫ₘ p) ∧
      ((zeroSection V).ker.comap π).comap u = (i.ker * (centreIdeal V J).comap π).comap u := by
  have gen : globalIdeal ((centreIdeal V J).comap (u ≫ₘ π)) = Ideal.span {l.appTop a} := by
    rw [he,Scheme.IdealSheafData.comap_comp]
    unfold globalIdeal at ha ⊢
    rw [Scheme.IdealSheafData.comap_ideal_top_eq_map_appTop,ha,Ideal.map_span,Set.image_singleton]
  have le : (zeroSection V).ker.comap (u ≫ₘ π) ≤ (centreIdeal V J).comap (u ≫ₘ π) := by
    apply Scheme.IdealSheafData.comap_mono
    rw [centreIdeal_eq_sup]; exact le_sup_left
  have div : Ideal.span {t} ≤ Ideal.span {l.appTop a} := by
    rw [← ht.global,← gen]; exact le _
  obtain ⟨w,ew⟩ := Ideal.mem_span_singleton.mp (div (Ideal.subset_span (Set.mem_singleton _)))
  subst t
  obtain ⟨⟨B,F,hF,hr⟩,ek⟩ := cylinder_fibre hb hy i hi ha u l hl w ht
  constructor
  · change Smooth (u ≫ₘ (π ≫ₘ down V ≫ₘ V.f) ≫ₘ p)
    rw [Category.assoc π,Category.assoc (down V),← Category.assoc u,← Category.assoc (u ≫ₘ π),hl,← hr]
    simp only [Category.assoc]
    infer_instance
  rw [← Scheme.IdealSheafData.comap_comp,Scheme.IdealSheafData.comap_mul,
    ← Scheme.IdealSheafData.comap_comp,ek]
  apply (Scheme.IdealSheafData.equivOfIsAffine (X := T)).injective
  change globalIdeal ((zeroSection V).ker.comap (u ≫ₘ π)) =
    globalIdeal (Scheme.IdealSheafData.ofIdealTop (X := T) (Ideal.span {w})) *
      globalIdeal ((centreIdeal V J).comap (u ≫ₘ π))
  rw [ht.global,gen,globalIdeal,Scheme.IdealSheafData.ofIdealTop_ideal_top,
    Ideal.span_singleton_mul_span_singleton,mul_comm]

theorem zero_neighbourhood [IsIntegral X] [IsLocallyNoetherian X]
    (hb : IsBlowupAlongIdealSheaf π (centreIdeal V J)) (hy : IsBlowupAlongIdealSheaf g J)
    [Smooth (g ≫ₘ V.f ≫ₘ p)] (i : Y ⟶ X) [IsClosedImmersion i] (hi : i ≫ₘ π = g ≫ₘ zeroSection V)
    (x : X) (h : stalkIdeal ((zeroSection V).ker.comap π) x ≠ stalkIdeal ((centreIdeal V J).comap π) x) :
    ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ₘ (π ≫ₘ (ambient V).f) ≫ₘ p) ∧
      ((zeroSection V).ker.comap π).comap U.ι = (i.ker * (centreIdeal V J).comap π).comap U.ι := by
  obtain ⟨hp,W,l,hx,hl,he⟩ := zero_cover hb hy x h
  obtain ⟨Q,a,hm,_,ha⟩ := hy.1 (l ⟨x,hx⟩)
  have : IsAffine Q.1.toScheme := Q.2
  let j := Q.1.ι
  let v := l ⁻¹ᵁ Q.1
  let r := v.ι ≫ₘ W.ι
  have hx' : x ∈ r.opensRange ⊓ π ⁻¹ᵁ patch (param V) 0 := ⟨⟨⟨⟨x,hx⟩,hm⟩,rfl⟩,hp⟩
  obtain ⟨U,hu,m,sub⟩ := exists_isAffineOpen_mem_and_subset hx'
  have : IsAffine U.toScheme := hu
  let b := IsOpenImmersion.lift r U.ι (by rintro _ ⟨z,rfl⟩; exact (sub z.2).1)
  let s := b ≫ₘ v.ι
  have es : s ≫ₘ W.ι = U.ι := (Category.assoc ..).trans (IsOpenImmersion.lift_fac ..)
  let q := IsOpenImmersion.lift j (s ≫ₘ l) (by
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (b z).2)
  have eq : q ≫ₘ j = s ≫ₘ l := IsOpenImmersion.lift_fac ..
  have hq : (U.ι ≫ₘ π) ≫ₘ down V = q ≫ₘ j ≫ₘ g := by
    rw [← Category.assoc q,eq,Category.assoc s,hl,← Category.assoc,es,Category.assoc]
  have hc : (centreIdeal V J).comap (U.ι ≫ₘ π) = J.comap (q ≫ₘ j ≫ₘ g) := by
    rw [← Category.assoc q,eq,Category.assoc s,← es,Category.assoc,
      Scheme.IdealSheafData.comap_comp _ s,he,← Scheme.IdealSheafData.comap_comp]
  have ga : globalIdeal (J.comap (j ≫ₘ g)) =
      Ideal.span {(j.appLE Q.1 ⊤ (Scheme.Opens.ι_preimage_self Q.1).ge).hom a} := by
    rw [Scheme.IdealSheafData.comap_comp,globalIdeal,Scheme.IdealSheafData.comap_ideal_eq_map_appLE
      _ _ Q _ (Scheme.Opens.ι_preimage_self Q.1).ge,ha,Ideal.map_span,Set.image_singleton]
  have h0 : U ≤ patch (π ≫ₘ param V) 0 := fun _ hz => (sub hz).2
  exact ⟨U,m,zero_chart hb hy i hi j _ ga U.ι q hq hc _ ⟨lift _ h0,by rw [Category.assoc,lift_chart],rfl⟩⟩

/-- No smoothness, reducedness or regular embedding hypothesis on `J`. -/
theorem zero_transform [IsIntegral X] [IsProper π] [LocallyOfFiniteType p]
    (hb : IsBlowupAlongIdealSheaf π (centreIdeal V J)) (hy : IsBlowupAlongIdealSheaf g J)
    [Smooth (g ≫ₘ V.f ≫ₘ p)] :
    ∃ i : Y ⟶ X, IsClosedImmersion i ∧ i ≫ₘ π = g ≫ₘ zeroSection V ∧
      (∀ y, i y ∈ ((π ≫ₘ (ambient V).f) ≫ₘ p).smoothLocus) ∧
      (zeroSection V).ker.comap π = i.ker * (centreIdeal V J).comap π := by
  let f := (π ≫ₘ (ambient V).f) ≫ₘ p
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨e,he⟩ := zero_strictTransform_iso V J hb hy
  let i := e.hom ≫ₘ (strictTransform π (centreIdeal V J) (zeroSection V).ker).subschemeι
  have hi : i ≫ₘ π = g ≫ₘ zeroSection V := (Category.assoc ..).trans he
  refine ⟨i,inferInstance,hi,?_,?_⟩
  · intro y
    obtain ⟨U,m,sm,_⟩ := zero_neighbourhood hb hy i hi (i y)
      (fun h => parameter_out hy i hi _ h (Set.mem_range_self y))
    have hm : U.ι ⁻¹ᵁ f.smoothLocus = ⊤ := by
      rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
    exact (show (⟨i y,m⟩ : U) ∈ U.ι ⁻¹ᵁ f.smoothLocus by rw [hm]; trivial)
  apply eq_of_locally_restrictIdeal_eq
  intro x
  by_cases h : stalkIdeal ((zeroSection V).ker.comap π) x = stalkIdeal ((centreIdeal V J).comap π) x
  · obtain ⟨U,m,ht,eq⟩ := exists_opens_stalkIdeal_eq_and_restrictIdeal_eq _ _ x h
    have hr : (i.ker.support : Set X) = Set.range i := by
      rw [Scheme.Hom.support_ker,i.isClosedMap.isClosed_range.closure_eq]
    have out : i.ker.comap U.ι = ⊤ := by
      apply comap_eq_top_of_notMem_support
      intro z hz
      exact parameter_out hy i hi _ (ht _ z.2) (hr ▸ hz)
    refine ⟨U,m,?_⟩
    rw [eq,restrictIdeal_eq,restrictIdeal_eq,Scheme.IdealSheafData.comap_mul,out,
      ← Scheme.IdealSheafData.one_eq_top,one_mul]
  obtain ⟨U,m,_,eq⟩ := zero_neighbourhood hb hy i hi x h
  exact ⟨U,m,eq⟩

#check zero_transform
#print axioms zero_chart
#print axioms zero_neighbourhood
#print axioms zero_transform
end H4.LM.Corrected.Pencil.Deformation
end
