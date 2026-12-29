import H4LogPrime
import H4BertiniAffine
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# アフィン方程式から滑らかな Cartier 因子へ

零点の被約閉部分スキームを取り、滑らかな局所商環の被約性から
その定義イデアルが各点で元の切断によって生成されることを示す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Hironaka
open H4.LM
namespace H4.LM.Bertini
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {X : Scheme.{0}} {k : Type} [Field k] (p : X ⟶ Spec (.of k))

def scalars (U : X.Opens) : k →+* Γ(X,U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom

theorem spec_scalars (U : X.affineOpens) :
    Spec.map (CommRingCat.ofHom (scalars p U.1)) = U.2.fromSpec ≫ p := by
  change Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫
    X.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op) = _
  rw [Spec.map_comp,Spec.map_comp,Category.assoc,← U.2.fromSpec_toSpecΓ_assoc,
    ← Category.assoc X.toSpecΓ,← Scheme.toSpecΓ_naturality]
  simp

theorem smooth_scalars [Smooth p] (U : X.affineOpens) :
    RingHom.Smooth (scalars p U.1) := by
  have h : Smooth (Spec.map (CommRingCat.ofHom (scalars p U.1))) := by
    rw [spec_scalars]
    infer_instance
  exact HasRingHomProperty.Spec_iff.mp h

def LocalEquation (s : ∀ z : X, X.presheaf.stalk z) (x : X) : Prop :=
  ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ f : Γ(X,U.1), f ≠ 0 ∧
    (∀ (z : X) (hz : z ∈ U.1), Ideal.span {X.presheaf.germ U.1 z hz f} = Ideal.span {s z}) ∧
    Smooth (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) ≫ U.2.fromSpec ≫ p)

private theorem unit_iff {R : Type} [CommRing R] {a b : R} (h : Ideal.span {a} = Ideal.span {b}) :
    IsUnit a ↔ IsUnit b := by rw [← Ideal.span_singleton_eq_top,h,Ideal.span_singleton_eq_top]

variable {p} {s : ∀ z : X, X.presheaf.stalk z}

private theorem closed (hs : ∀ x, LocalEquation p s x) : IsClosed {x | ¬ IsUnit (s x)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U,hxU,f,_,hf,_⟩ := hs x
  refine ⟨X.basicOpen f,?_,(X.basicOpen f).isOpen,(X.mem_basicOpen f x hxU).mpr
    ((unit_iff (hf x hxU)).mpr (not_not.mp hx))⟩
  intro z hz
  have h := X.basicOpen_le f hz
  exact not_not.mpr ((unit_iff (hf z h)).mp ((X.mem_basicOpen f z h).mp hz))

private theorem chart_ideal (Z : Closeds X) (hz : ∀ x, x ∈ Z ↔ ¬ IsUnit (s x))
    (U : X.affineOpens) (f : Γ(X,U.1))
    (hf : ∀ (z : X) (h : z ∈ U.1), Ideal.span {X.presheaf.germ U.1 z h f} = Ideal.span {s z})
    (sm : Smooth (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) ≫
      U.2.fromSpec ≫ p)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal U = Ideal.span {f} := by
  have eq : U.2.fromSpec ⁻¹' (Z : Set X) = PrimeSpectrum.zeroLocus (Ideal.span {f} : Set Γ(X,U.1)) := by
    rw [PrimeSpectrum.zeroLocus_span]
    ext y
    have hy : U.2.fromSpec y ∈ U.1 := by
      change y ∈ U.2.fromSpec ⁻¹ᵁ U.1
      rw [U.2.fromSpec_preimage_self]; trivial
    change U.2.fromSpec y ∈ Z ↔ _
    rw [hz,← unit_iff (hf _ hy),← X.mem_basicOpen f _ hy]
    change y ∉ U.2.fromSpec ⁻¹ᵁ X.basicOpen f ↔ _
    rw [U.2.fromSpec_preimage_basicOpen,PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff,
      PrimeSpectrum.mem_basicOpen,not_not]
    rfl
  have hred := Hironaka.isReduced_of_smooth (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (Ideal.span {f}))) ≫ U.2.fromSpec ≫ p)
  have rad : (Ideal.span {f}).IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).mpr ((affine_isReduced_iff _).mp hred)
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal,eq,PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
    rad.radical]

theorem divisor [IsIntegral X] (hs : ∀ x, LocalEquation p s x) :
    ∃ D : X.IdealSheafData, IsSmoothDivisor p D ∧
      (∀ z, z ∈ D.support ↔ ¬ IsUnit (s z)) ∧
      ∀ z, stalkIdeal D z = Ideal.span {s z} := by
  let Z : Closeds X := ⟨_,closed hs⟩
  let D := Scheme.IdealSheafData.vanishingIdeal Z
  choose U hu f hn hf sm using (fun x => hs x)
  have eq (x : X) : D.ideal (U x) = Ideal.span {f x} :=
    chart_ideal (s:=s) Z (fun _ => Iff.rfl) _ _ (hf x) (sm x)
  refine ⟨D,(isSmoothDivisor_iff _ _).mpr ⟨?_,?_⟩,?_,?_⟩
  · intro x
    have : Nonempty (U x).1 := ⟨⟨x,hu x⟩⟩
    exact ⟨U x,f x,hu x,mem_nonZeroDivisors_iff_ne_zero.mpr (hn x),eq x⟩
  · let T (y : D.subscheme) := U (D.subschemeι y)
    let V : D.subscheme.OpenCover := Scheme.Cover.mkOfCovers D.subscheme
      (fun y => Spec (D.subschemeCover.X (T y))) (fun y => D.subschemeCover.f (T y))
      (by
        intro y
        refine ⟨y,?_⟩
        change y ∈ (D.subschemeCover.f (T y)).opensRange
        rw [D.opensRange_subschemeCover_map]
        exact hu _) (by intro; infer_instance)
    apply (IsZariskiLocalAtSource.iff_of_openCover V).mpr
    intro y
    change Smooth (D.subschemeCover.f (T y) ≫ D.subschemeι ≫ p)
    rw [← Category.assoc,D.subschemeCover_map_subschemeι,D.glueDataObjι_ι,Category.assoc]
    have aux (x : X) : Smooth (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (D.ideal (U x)))) ≫ (U x).2.fromSpec ≫ p) := by
      rw [eq]
      exact sm x
    exact aux (D.subschemeι y)
  · intro z
    change z ∈ (D.support : Set X) ↔ _
    unfold D
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact Iff.rfl
  · intro z
    rw [stalkIdeal_eq_map_germ _ _ (U z) (hu z),eq,Ideal.map_span,Set.image_singleton]
    exact hf z z (hu z)

#print axioms divisor
end H4.LM.Bertini
end
