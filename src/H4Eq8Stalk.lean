import H4Eq8Image
import H4Eq8Generators
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks

/-! # Surjectivity on stalks through a simple adjunction

Use a possibly different neighbourhood for each scalar of the old field.
Only one section on one open is needed for the new generator.
-/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme IntermediateField
namespace H4.LM.Corrected.Pencil.ImageChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
variable {X : Scheme.{0}} {L : Type} [Field L]

noncomputable def residueMap (p : Spec (.of L) ⟶ X) :
    X.residueField (p (IsLocalRing.closedPoint L)) →+* L :=
  (descResidueField (stalkClosedPointTo p)).hom

theorem atPoint_mem (p : Spec (.of L) ⟶ X) (V : X.Opens) (hp : ⊤ ≤ p ⁻¹ᵁ V) (x : Γ(X,V)) :
    atPoint p V hp x ∈ (residueMap p).fieldRange := by
  let η := IsLocalRing.closedPoint L
  have e : p η ∈ V := hp (show η ∈ (⊤ : (Spec (.of L)).Opens) from trivial)
  have h : X.presheaf.germ V _ e ≫ X.residue _ ≫ descResidueField (stalkClosedPointTo p) =
      p.appLE V ⊤ hp ≫ (ΓSpecIso (.of L)).hom := by
    rw [residue_descResidueField, germ_stalkClosedPointTo, Hom.appLE, Category.assoc]
    rfl
  exact ⟨X.residue _ (X.presheaf.germ V _ e x),congr($(h).hom x)⟩

theorem stalks_of_residue (p : Spec (.of L) ⟶ X) (h : Function.Surjective (residueMap p)) :
    SurjectiveOnStalks p := by
  constructor
  intro x
  obtain rfl : x = IsLocalRing.closedPoint L := Subsingleton.elim _ _
  intro t
  obtain ⟨y,hy⟩ := h ((stalkClosedPointIso (.of L)).hom t)
  obtain ⟨z,rfl⟩ := X.residue_surjective _ y
  refine ⟨z,(stalkClosedPointIso (.of L)).commRingCatIsoToRingEquiv.injective ?_⟩
  exact (congr($(residue_descResidueField (stalkClosedPointTo p)).hom z)).symm.trans hy

variable {Y : Scheme.{0}} {K : Type} [Field K]

theorem value_exists (x : Spec (.of K) ⟶ X) [SurjectiveOnStalks x] (c : K) :
    ∃ (U : X.Opens) (hx : ⊤ ≤ x ⁻¹ᵁ U) (r : Γ(X,U)), atPoint x U hx r = c := by
  obtain ⟨t,ht⟩ := (stalkClosedPointIso (.of K)).commRingCatIsoToRingEquiv.surjective c
  obtain ⟨z,hz⟩ := x.stalkMap_surjective (IsLocalRing.closedPoint K) t
  obtain ⟨U,hU,r,hr⟩ := X.presheaf.exists_germ_eq z
  have hx : ⊤ ≤ x ⁻¹ᵁ U := (preimage_eq_top_of_closedPoint_mem x hU).ge
  refine ⟨U,hx,r,?_⟩
  have e : X.presheaf.germ U _ hU ≫ stalkClosedPointTo x = x.appLE U ⊤ hx ≫ (ΓSpecIso (.of K)).hom := by
    rw [germ_stalkClosedPointTo,Hom.appLE,Category.assoc]
    rfl
  refine (congr($(e).hom r)).symm.trans ?_
  change (stalkClosedPointIso (.of K)).commRingCatIsoToRingEquiv
    (x.stalkMap _ (X.presheaf.germ U _ hU r)) = c
  rw [hr,hz,ht]

theorem value_map (x : Spec (.of K) ⟶ X) (φ : K →+* L) {U : X.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (h : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ x) ⁻¹ᵁ U) (r : Γ(X,U)) :
    atPoint (Spec.map (CommRingCat.ofHom φ) ≫ x) U h r = φ (atPoint x U hx r) := by
  unfold atPoint
  rw [← Hom.appLE_comp_appLE _ x U ⊤ ⊤ hx le_rfl,Category.assoc]
  change (x.appLE U ⊤ hx ≫ (Spec.map (CommRingCat.ofHom φ)).appTop ≫ (ΓSpecIso (.of L)).hom).hom r = _
  rw [ΓSpecIso_naturality]
  rfl

theorem from_base (x : Spec (.of K) ⟶ X) [SurjectiveOnStalks x] (φ : K →+* L)
    (p : Spec (.of L) ⟶ Y) (f : Y ⟶ X) (eq : p ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ x)
    (c : K) : φ c ∈ (residueMap p).fieldRange := by
  obtain ⟨U,hx,r,rfl⟩ := value_exists x c
  have h : ⊤ ≤ (Spec.map (CommRingCat.ofHom φ) ≫ x) ⁻¹ᵁ U := fun _ _ => hx trivial
  rw [← value_map x φ hx h r]
  have hp : ⊤ ≤ p ⁻¹ᵁ f ⁻¹ᵁ U := by rw [← Hom.comp_preimage,eq]; exact h
  have hh := atPoint_mem p _ hp ((f.app U).hom r)
  rw [Hom.app_eq_appLE,atPoint_comp] at hh
  simpa only [eq] using hh

theorem adjoin_stalks [Algebra K L] (a : L) (x : Spec (.of K) ⟶ X) [SurjectiveOnStalks x]
    (p : Spec (.of K⟮a⟯) ⟶ Y) (f : Y ⟶ X)
    (eq : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K K⟮a⟯)) ≫ x)
    (V : Y.Opens) (hp : ⊤ ≤ p ⁻¹ᵁ V) (r : Γ(Y,V)) (hr : atPoint p V hp r = AdjoinSimple.gen K a) :
    SurjectiveOnStalks p := by
  apply stalks_of_residue
  apply Equation.generator_surjective (A := K)
  · exact from_base x _ p f eq
  · rw [← hr]
    exact atPoint_mem p V hp r

/-- Read the new generator on the second factor. The same point on the image
is stalk-surjective for both algebraic and transcendental adjunctions. -/
theorem ratio_stalks [Algebra K L] (a : L) (x : Spec (.of K) ⟶ X) [SurjectiveOnStalks x]
    (p : Spec (.of K⟮a⟯) ⟶ Y) (f : Y ⟶ X)
    (eq : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K K⟮a⟯)) ≫ x)
    {P : Scheme.{0}} (g : Y ⟶ P) (D : P.Opens) (hg : ⊤ ≤ (p ≫ g) ⁻¹ᵁ D)
    (q : Γ(P,D)) (hq : atPoint (p ≫ g) D hg q = AdjoinSimple.gen K a) :
    SurjectiveOnStalks p ∧ SurjectiveOnStalks p.toImage := by
  have : SurjectiveOnStalks p := by
    refine adjoin_stalks a x p f eq (g ⁻¹ᵁ D) hg ((g.app D).hom q) ?_
    rw [Hom.app_eq_appLE]
    exact (atPoint_comp p g (U := D) le_rfl hg q).trans hq
  have : SurjectiveOnStalks (p.toImage ≫ p.imageι) := by rw [Hom.toImage_imageι]; infer_instance
  exact ⟨inferInstance, SurjectiveOnStalks.of_comp p.toImage p.imageι⟩

/-- Use the actual map on residue fields, including in positive relative dimension. -/
theorem residue_tower (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    Equation.Tower (Y.residueField (f x)) (X.residueField x)
      (Module.finrank (Y.residueField (f x)) (X.residueField x)) := by
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Algebra.EssFiniteType (Y.residueField (f x)) (X.residueField x) :=
    RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap f x)
  exact Equation.tower _ _

/-- Change presentation without losing the specified composite or the image point. -/
theorem transport {E : Type} [Field E] [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (f : X ⟶ Y) (x : Spec (.of K) ⟶ Y) (v : Spec (.of L) ⟶ X) [SurjectiveOnStalks v]
    (eq : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ x) :
    ∃ q : Spec (.of E) ⟶ X, SurjectiveOnStalks q ∧
      q ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K E)) ≫ x ∧
      ∀ s t, q s = v t := by
  let u := CommRingCat.ofHom e.toRingEquiv.toRingHom
  refine ⟨Spec.map u ≫ v,?_,?_,?_⟩
  · have : IsIso u := e.toRingEquiv.toCommRingCatIso.isIso_hom
    infer_instance
  · rw [Category.assoc, eq, ← Category.assoc, ← Spec.map_comp]
    have ha : CommRingCat.ofHom (algebraMap K L) ≫ u = CommRingCat.ofHom (algebraMap K E) := by
      ext a
      exact e.commutes a
    rw [ha]
  · intro s t
    exact congrArg (fun r => v r) (Subsingleton.elim (Spec.map u s) t)

#print axioms residue_tower
#print axioms transport
#print axioms atPoint_mem
#print axioms stalks_of_residue
#print axioms value_exists
#print axioms value_map
#print axioms from_base
#print axioms adjoin_stalks
#print axioms ratio_stalks
end H4.LM.Corrected.Pencil.ImageChart
