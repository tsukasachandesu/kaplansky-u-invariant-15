import H4Eq8Adjunction

/-! # The integral image and the two polynomial kernels after principalizing the coefficients

All evaluations use the prescribed field point, including the fraction field
structure on the coordinate ring of each nonempty affine open.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.Stacks433
open H4.Generic.Cycles H4.Work.T03 IntermediateField
namespace H4.LM.Corrected.Pencil.Deformation
open ImageChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k K L : Type} [Field k] [Field K] [Field L] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    (V : Source p) (x : Spec (.of K) ⟶ V.Y) [SurjectiveOnStalks x]

variable [Algebra K L]

theorem point_fraction {X : Scheme.{0}} [IsIntegral X]
    (u : Spec (.of K) ⟶ X) [SurjectiveOnStalks u]
    (hu : ∀ t, u t = genericPoint X) {U : X.Opens} (hU : IsAffineOpen U)
    (h : ⊤ ≤ u ⁻¹ᵁ U) :
    letI := (atPoint u U h).toAlgebra
    IsFractionRing Γ(X,U) K := by
  let t := IsLocalRing.closedPoint K
  have hm : u t ∈ U := h (show t ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
  let := (atPoint u U h).toAlgebra
  have : FaithfulSMul Γ(X,U) K := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    have hi : ∀ (A : (Spec (.of K)).affineOpens) (B : X.affineOpens), Nonempty A.1 →
        Nonempty B.1 → ∀ (e : A.1 ≤ u ⁻¹ᵁ B.1), Function.Injective (u.appLE B.1 A.1 e) :=
      ((tfae_isDominant_of_isIntegral u).out 1 3).mp (hu _)
    exact (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective.comp
      (hi ⟨⊤,isAffineOpen_top _⟩ ⟨U,hU⟩ ⟨⟨t,trivial⟩⟩ ⟨⟨_,hm⟩⟩ h)
  apply IsFractionRing.of_field
  intro z
  let f := (Scheme.stalkClosedPointTo u).hom
  obtain ⟨a,ha⟩ := (stalkClosedPointIso (.of K)).commRingCatIsoToRingEquiv.surjective z
  obtain ⟨w,hw⟩ := u.stalkMap_surjective t a
  have hz : f w = z := (congrArg (stalkClosedPointIso (.of K)).hom.hom hw).trans ha
  let := (X.presheaf.germ U _ hm).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨u t,hm⟩
  let S := (hU.primeIdealOf ⟨u t,hm⟩).asIdeal.primeCompl
  obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj S w
  have ev (b : Γ(X,U)) : f (algebraMap Γ(X,U) (X.presheaf.stalk (u t)) b) = atPoint u U h b := by
    have eq : X.presheaf.germ U _ hm ≫ₘ Scheme.stalkClosedPointTo u =
        u.appLE U ⊤ h ≫ₘ (Scheme.ΓSpecIso (.of K)).hom := by
      rw [Scheme.germ_stalkClosedPointTo,Scheme.Hom.appLE,Category.assoc]
      rfl
    exact congr($(eq).hom b)
  have hs := (IsLocalization.map_units (X.presheaf.stalk (u t)) (M := S) s).map f
  rw [ev] at hs
  refine ⟨r,s.val,(eq_div_iff hs.ne_zero).mpr ?_⟩
  have q := congrArg f e
  rw [map_mul,hz,ev,ev] at q
  exact q

open Hironaka

theorem image_point {X : Scheme.{0}} (y : Spec (.of K) ⟶ X) :
    letI := image_integral y
    ∀ t, y.toImage t = genericPoint y.image := by
  let := image_integral y
  intro t
  rw [Subsingleton.elim t (genericPoint (Spec (.of K)))]
  exact ((tfae_isDominant_of_isIntegral y.toImage).out 0 1).mp (inferInstance : IsDominant y.toImage)

theorem algebraic_avoid (hx : x (IsLocalRing.closedPoint K) = genericPoint V.Y)
    {a : L} (ha : _root_.IsIntegral K a) (y : Spec (.of K⟮a⟯) ⟶ total V) [SurjectiveOnStalks y]
    (hy : y ≫ₘ down V = Spec.map (CommRingCat.ofHom (algebraMap K K⟮a⟯)) ≫ₘ x) :
    NonzeroOnComponents y.ker := by
  rw [nonzeroOnComponents_iff, irreducibleComponents_eq_singleton]
  rintro _ (rfl : _ = Set.univ) h
  rw [Scheme.Hom.support_ker] at h
  have dom : IsDominant y := ⟨fun w => h (Set.mem_univ w)⟩
  have gy : y (IsLocalRing.closedPoint K⟮a⟯) = genericPoint (total V) := by
    rw [Subsingleton.elim (IsLocalRing.closedPoint K⟮a⟯) (genericPoint (Spec (.of K⟮a⟯)))]
    exact ((tfae_isDominant_of_isIntegral y).out 0 1).mp dom
  have ex := (point_height (V.f ≫ₘ p) x).1
  have ey := (point_height (down V ≫ₘ V.f ≫ₘ p) y).1
  let j := CommRingCat.ofHom (algebraMap K K⟮a⟯)
  have hj : fieldDegree j.hom ≠ 0 := by
    change fieldDegree (algebraMap K K⟮a⟯) ≠ 0
    unfold fieldDegree
    rw [toAlgebra_algebraMap,Equation.simple_degree]
    exact (minpoly.natDegree_pos ha).ne'
  rw [hx] at ex
  rw [gy,← Category.assoc,hy,Category.assoc,ResidueHeight.tr_finite _ j hj,← ex] at ey
  have eq : (ambient V).dim = V.dim := congrArg ENat.toNat ey
  rw [ambient_dim] at eq
  omega

theorem coefficient_kernels (hx : ∀ t, x t = genericPoint V.Y)
    {a : L} (ha : _root_.IsIntegral K a) (hne : a ≠ 0)
    (b : V.Y ⟶ projectiveSpace k (minpoly K a).natDegree)
    (j : Fin ((minpoly K a).natDegree+1)) (hj : (minpoly K a).coeff j ≠ 0)
    (hb : ⊤ ≤ (x ≫ₘ b) ⁻¹ᵁ window k j)
    (ev : ∀ l, atPoint (x ≫ₘ b) _ hb (ImageChart.ratio k j l) =
      (minpoly K a).coeff l / (minpoly K a).coeff j)
    {U : V.Y.Opens} (hu : IsAffineOpen U) (e : U ≤ b ⁻¹ᵁ window k j) (w : V.Y) (hw : w ∈ U) :
    let F := Equation.row fun l => (b.appLE _ U e).hom (ImageChart.ratio k j l)
    let z := AdjoinSimple.gen K a
    ∃ h : ⊤ ≤ x ⁻¹ᵁ U,
      let f := (algebraMap K K⟮a⟯).comp (atPoint x U h)
      F.natDegree = (minpoly K a).natDegree ∧ F.coeff 0 ≠ 0 ∧
      Equation.Defines f z F ∧ Equation.Defines f z⁻¹ (Polynomial.reflect (minpoly K a).natDegree F) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := by
    intro t _
    change x t ∈ U
    rw [hx]
    exact ((genericPoint_spec V.Y).specializes (Set.mem_univ w)).mem_open U.isOpen hw
  have : Nonempty U := ⟨⟨w,hw⟩⟩
  let := (atPoint x U h).toAlgebra
  have := point_fraction x hx hu h
  let u := fun l => (b.appLE _ U e).hom (ImageChart.ratio k j l)
  have eq (l) : algebraMap Γ(V.Y,U) K (u l) = (minpoly K a).coeff l / (minpoly K a).coeff j :=
    (atPoint_comp x b (U := window k j) e h (ImageChart.ratio k j l)).trans (ev l)
  obtain ⟨deg,ne,fin,rev,_⟩ := Equation.adjoin_charts ha hne u j hj eq
  exact ⟨h,deg.trans (Equation.simple_degree K a),ne,fin,rev⟩

variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] (d : ℤ)

theorem algebraic_rows (hx : x (IsLocalRing.closedPoint K) = genericPoint V.Y)
    {a : L} (ha : _root_.IsIntegral K a) (hne : a ≠ 0) :
    let m := minpoly K a
    ∃ (A : Source p) (u : Spec (.of K) ⟶ A.Y) (b : A.Y ⟶ projectiveSpace k m.natDegree)
      (y : Spec (.of K⟮a⟯) ⟶ total A),
      SurjectiveOnStalks u ∧ (∀ t, u t = genericPoint A.Y) ∧ u ≫ₘ A.f = x ≫ₘ V.f ∧
      bareValue d A = bareValue d V ∧ b ≫ₘ projectiveMap k m.natDegree = A.f ≫ₘ p ∧
      SurjectiveOnStalks y.toImage ∧ IsIntegral y.image ∧ NonzeroOnComponents y.ker ∧
      y ≫ₘ down A = Spec.map (CommRingCat.ofHom (algebraMap K K⟮a⟯)) ≫ₘ u ∧
      (∃ h : ⊤ ≤ (y ≫ₘ param A) ⁻¹ᵁ window k (0 : Fin 2),
        atPoint (y ≫ₘ param A) _ h (ImageChart.ratio k (0 : Fin 2) 1) = AdjoinSimple.gen K a) ∧
      ∀ (j : Fin (m.natDegree+1)) (U : A.Y.Opens), IsAffineOpen U →
        ∀ e : U ≤ b ⁻¹ᵁ window k j, Nonempty U →
        let F := Equation.row fun l => (b.appLE _ U e).hom (ImageChart.ratio k j l)
        let z := AdjoinSimple.gen K a
        ∃ h : ⊤ ≤ u ⁻¹ᵁ U, let f := (algebraMap K K⟮a⟯).comp (atPoint u U h)
          F.natDegree = m.natDegree ∧ F.coeff 0 ≠ 0 ∧
          Equation.Defines f z F ∧ Equation.Defines f z⁻¹ (Polynomial.reflect m.natDegree F) := by
  intro m
  obtain ⟨A,u,b,su,hu,eu,eq,eb,ev⟩ := coefficient_model V x d hx ha
  obtain ⟨y,sy,si,hy,he⟩ := added_point A u a
  refine ⟨A,u,b,y,su,hu,eu,eq,eb,si,image_integral y,algebraic_avoid A u (hu _) ha y hy,hy,he,?_⟩
  rintro j U hU e ⟨w,hw⟩
  obtain ⟨hj,hb,h⟩ := ev j w (e hw)
  exact coefficient_kernels A u hu ha hne b j hj hb h hU e w hw

#print axioms point_fraction
#print axioms image_point
#print axioms algebraic_avoid
#print axioms coefficient_kernels
#print axioms algebraic_rows
end H4.LM.Corrected.Pencil.Deformation
end
