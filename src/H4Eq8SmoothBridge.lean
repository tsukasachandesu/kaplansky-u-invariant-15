import H4Eq8Image
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Use the same scalar map for an image chart and its smoothness test

The scalar map is the `appLE` form of `Bertini.scalars`; this version avoids
importing the resolution tower in the image-ring calculations.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace H4.LM.Corrected.Pencil.ImageChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option relaxedAutoImplicit false
variable {X P : Scheme.{0}} {k L : Type} [Field k] [Field L]

noncomputable abbrev scalar (b : P ⟶ Spec (.of k)) (D : P.Opens) : k →+* Γ(P,D) :=
  ((ΓSpecIso (.of k)).inv ≫ b.appLE ⊤ D le_top).hom

theorem scalar_spec (b : P ⟶ Spec (.of k)) (D : P.Opens) (hd : IsAffineOpen D) :
    Spec.map (CommRingCat.ofHom (scalar b D)) = hd.fromSpec ≫ b := by
  change Spec.map ((ΓSpecIso (.of k)).inv ≫ b.appTop ≫ P.presheaf.map
    (homOfLE (show D ≤ ⊤ from le_top)).op) = _
  rw [Spec.map_comp,Spec.map_comp,Category.assoc,← hd.fromSpec_toSpecΓ_assoc,
    ← Category.assoc P.toSpecΓ,← Scheme.toSpecΓ_naturality]
  simp

theorem scalar_comp (b : P ⟶ Spec (.of k)) (D : P.Opens) (f : X ⟶ P)
    (V : X.Opens) (hv : V ≤ f ⁻¹ᵁ D) :
    (f.appLE D V hv).hom.comp (scalar b D) = scalar (f ≫ b) V := by
  change (((ΓSpecIso (.of k)).inv ≫ b.appLE ⊤ D le_top) ≫ f.appLE D V hv).hom = _
  rw [Category.assoc,Hom.appLE_comp_appLE]

theorem smooth_iff (b : P ⟶ Spec (.of k)) (D : P.Opens) (hd : IsAffineOpen D) :
    letI := (scalar b D).toAlgebra
    Algebra.Smooth k Γ(P,D) ↔ Smooth (D.ι ≫ b) := by
  let := (scalar b D).toAlgebra
  have e : Algebra.Smooth k Γ(P,D) ↔ Smooth (hd.fromSpec ≫ b) := by
    rw [← scalar_spec, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.symm
  rw [e]
  constructor
  · intro h
    rw [← hd.isoSpec_hom_fromSpec,Category.assoc]
    infer_instance
  · intro h
    rw [← hd.isoSpec_inv_ι_assoc]
    infer_instance

theorem smooth_cover (b : P ⟶ Spec (.of k)) (h : ∀ x : P, ∃ D : P.Opens, x ∈ D ∧
    IsAffineOpen D ∧ (letI := (scalar b D).toAlgebra; Algebra.Smooth k Γ(P,D))) : Smooth b := by
  choose D mem aff sm using h
  refine IsZariskiLocalAtSource.of_iSup_eq_top D ?_ (fun x => (smooth_iff b _ (aff x)).mp (sm x))
  apply top_unique
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,mem x⟩

theorem scalar_value [Algebra k L] (b : P ⟶ Spec (.of k)) (D : P.Opens) (p : Spec (.of L) ⟶ P)
    (hp : ⊤ ≤ p ⁻¹ᵁ D) (eq : p ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k L))) (a : k) :
    atPoint p D hp (scalar b D a) = algebraMap k L a := by
  have e := atPoint_comp p b (V := D) (U := ⊤) le_top hp ((ΓSpecIso (.of k)).inv a)
  refine e.trans ?_
  simp only [eq]
  let φ := CommRingCat.ofHom (algebraMap k L)
  change ((ΓSpecIso (.of k)).inv ≫ (Spec.map φ).appTop ≫ (ΓSpecIso (.of L)).hom).hom a = _
  rw [ΓSpecIso_naturality,Iso.inv_hom_id_assoc]
  rfl

/-- Both the algebra map and the generators are read from the given projections. -/
theorem image_chart [Algebra k L] {S Y : Scheme.{0}} {f : Y ⟶ S} {g : Y ⟶ P}
    {a : S ⟶ Spec (.of k)} {b : P ⟶ Spec (.of k)} (h : IsPullback f g a b)
    {U : S.Opens} {D : P.Opens} {V : Y.Opens} (hu : IsAffineOpen U) (hd : IsAffineOpen D)
    (hv : V = f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ D) (p : Spec (.of L) ⟶ Y)
    (hf : ⊤ ≤ (p ≫ f) ⁻¹ᵁ U) (hg : ⊤ ≤ (p ≫ g) ⁻¹ᵁ D)
    (eq : (p ≫ g) ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    {ι : Type} (q : ι → Γ(P,D)) (hq : Function.Surjective (MvPolynomial.eval₂Hom (scalar b D) q)) :
    letI := (scalar (p.imageι ≫ g ≫ b) (p.imageι ⁻¹ᵁ V)).toAlgebra
    IsAffineOpen (p.imageι ⁻¹ᵁ V) ∧
    ∃ e : Γ(p.image, p.imageι ⁻¹ᵁ V) →ₐ[k] L, e.toRingHom = atPoint p.toImage _ (covers hv p hf hg) ∧
      Function.Injective e ∧ e.range = Algebra.adjoin k (Set.range (atPoint (p ≫ f) U hf) ∪
        Set.range (fun t => atPoint (p ≫ g) D hg (q t))) := by
  refine ⟨(affine h hu hd hv).preimage p.imageι,?_⟩
  have v := image_range h hu hd hv p hf hg (scalar b D) q hq (scalar_value b D _ hg eq)
  rw [scalar_comp,Category.assoc] at v
  exact v

#print axioms scalar_spec
#print axioms scalar_comp
#print axioms smooth_iff
#print axioms smooth_cover
#print axioms scalar_value
#print axioms image_chart
end H4.LM.Corrected.Pencil.ImageChart
