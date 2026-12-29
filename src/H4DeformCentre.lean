import H4DeformAmbient
import H4BlowupImmersion
import H4LogPrime
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupProper
import ResolutionCharZero.Charts.BlowupSmoothness
import ResolutionCharZero.Charts.BlowupSubscheme
import ResolutionCharZero.Coordinates.SmoothCenterChart

/-! # The centre `Z × {0}` and the ambient blowup of the deformation pencil -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM Desingularization.Blowup
namespace H4.LM.Corrected.Pencil.Deformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} (V : Source p)
    (J : V.Y.IdealSheafData)

/-- The closed immersion `Z × {0} → V × ℙ¹`. -/
abbrev centreι : J.subscheme ⟶ total V := J.subschemeι ≫ₘ zeroSection V

/-- The scheme-theoretic ideal of `Z × {0}` in the ambient product. -/
def centreIdeal : (total V).IdealSheafData := (centreι V J).ker

/-- Scheme-theoretic restriction to the zero fibre recovers the original centre. -/
theorem centre_comap_zero : (centreIdeal V J).comap (zeroSection V) = J := by
  have sq : IsPullback J.subschemeι (𝟙 _) (zeroSection V) (centreι V J) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  have h := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (centreι V J) (zeroSection V)
  have e := Scheme.Hom.ker_comp_of_isIso sq.isoPullback.hom
    (pullback.fst (zeroSection V) (centreι V J))
  rw [sq.isoPullback_hom_fst, J.ker_subschemeι] at e
  exact h.symm.trans e.symm

/-- In the ambient product the centre is the intersection of the zero fibre
and the inverse image of `Z`: its ideal is the sum of the two ideals. -/
theorem centreIdeal_eq_sup : centreIdeal V J = (zeroSection V).ker ⊔ J.comap (down V) := by
  let i := zeroSection V
  let d := down V
  let I := i.ker ⊔ J.comap d
  change (J.subschemeι ≫ₘ i).ker = I
  have hid : i ≫ₘ d = 𝟙 _ := zeroSection_down V
  apply le_antisymm
  · have hle : i.ker ≤ I.subschemeι.ker := by
      rw [I.ker_subschemeι]
      exact le_sup_left
    let f := IsClosedImmersion.lift i I.subschemeι hle
    have hf : f ≫ₘ i = I.subschemeι := IsClosedImmersion.lift_fac i _ _
    have hfd : f = I.subschemeι ≫ₘ d := by
      rw [← hf, Category.assoc, hid, Category.comp_id]
    have hJ : J.subschemeι.ker ≤ f.ker := by
      rw [J.ker_subschemeι, hfd, Scheme.Hom.ker_comp,
        Scheme.IdealSheafData.le_map_iff_comap_le, I.ker_subschemeι]
      exact le_sup_right
    let e := IsClosedImmersion.lift J.subschemeι f hJ
    have he : e ≫ₘ J.subschemeι = f := IsClosedImmersion.lift_fac _ _ _
    have hj : e ≫ₘ (J.subschemeι ≫ₘ i) = I.subschemeι := by
      rw [← Category.assoc, he, hf]
    rw [← I.ker_subschemeι, ← hj]
    exact e.le_ker_comp _
  · refine sup_le (J.subschemeι.le_ker_comp i) ?_
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_ker,
      Category.assoc, hid, Category.comp_id, J.ker_subschemeι]

/-- The support of the deformation centre lies on the zero fibre. -/
theorem centre_support_le : ((centreIdeal V J).support : Set (total V)) ⊆
    Set.range (zeroSection V) := by
  change ((centreι V J).ker.support : Set (total V)) ⊆ _
  rw [Scheme.Hom.support_ker, (centreι V J).isClosedMap.isClosed_range.closure_eq]
  rintro _ ⟨z, rfl⟩
  exact ⟨J.subschemeι z, rfl⟩

private theorem centre_support_ne_univ : ((centreIdeal V J).support : Set (total V)) ≠
    Set.univ := by
  intro e
  have m := centre_support_le V J
    (show genericPoint (total V) ∈ (centreIdeal V J).support by
      change genericPoint (total V) ∈ ((centreIdeal V J).support : Set (total V))
      rw [e]; trivial)
  exact (zeroPrime V).generic_away m

/-- The zero-fibre embedding of a smooth centre remains smooth over the ground field. -/
theorem centre_smooth (hJ : Smooth (J.subschemeι ≫ₘ V.f ≫ₘ p)) :
    Smooth ((centreIdeal V J).subschemeι ≫ₘ (ambient V).f ≫ₘ p) := by
  let i := centreι V J
  have hi : IsIso i.toImage := inferInstance
  have he : i.toImage ≫ₘ (centreIdeal V J).subschemeι ≫ₘ (ambient V).f ≫ₘ p =
      J.subschemeι ≫ₘ V.f ≫ₘ p := by
    change i.toImage ≫ₘ i.imageι ≫ₘ (down V ≫ₘ V.f) ≫ₘ p = _
    rw [← Category.assoc i.toImage, i.toImage_imageι]
    change (J.subschemeι ≫ₘ zeroSection V) ≫ₘ (down V ≫ₘ V.f) ≫ₘ p = _
    simp only [Category.assoc]
    rw [← Category.assoc (zeroSection V), zeroSection_down, Category.id_comp]
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) i.toImage _).mp
  show Smooth (i.toImage ≫ₘ (centreIdeal V J).subschemeι ≫ₘ (ambient V).f ≫ₘ p)
  rw [he]
  exact hJ

/-- The strict transform of the zero fibre is the given blowup of `V` over `V`. -/
theorem zero_strictTransform_iso {W U : Scheme.{0}} {π : W ⟶ total V} {g : U ⟶ V.Y}
    (hπ : IsBlowupAlongIdealSheaf π (centreIdeal V J)) (hg : IsBlowupAlongIdealSheaf g J) :
    ∃ e : U ≅ (strictTransform π (centreIdeal V J) (zeroSection V).ker).subscheme,
      e.hom ≫ₘ (strictTransform π (centreIdeal V J) (zeroSection V).ker).subschemeι ≫ₘ π =
        g ≫ₘ zeroSection V := by
  have hn := LocallyOfFiniteType.isLocallyNoetherian ((ambient V).f ≫ₘ p)
  have hW := Hironaka.isLocallyNoetherian_of_isBlowup π (centreIdeal V J) hπ
  have h := Hironaka.isBlowup_strictTransformLift (zeroSection V) π (centreIdeal V J) hπ
  rw [centre_comap_zero] at h
  obtain ⟨e, he⟩ := hg.exists_iso h
  exact ⟨e, by rw [← Hironaka.strictTransformLift_comp, ← Category.assoc, he]⟩

variable [CharZero k]

/-- A smooth centre yields the ambient blowup as a source over the original base.
The construction only needs the smoothness of the centre here, not its connectedness. -/
theorem exists_ambient_blowup (hJ : Smooth (J.subschemeι ≫ₘ V.f ≫ₘ p)) :
    ∃ (M : Source p) (π : M.Y ⟶ total V),
      π ≫ₘ (ambient V).f = M.f ∧ IsBlowupAlongIdealSheaf π (centreIdeal V J) := by
  obtain ⟨W, π, hb⟩ := exists_isBlowupAlongIdealSheaf (total V) (centreIdeal V J)
  have hn := Hironaka.isNoetherian_of_locallyOfFiniteType ((ambient V).f ≫ₘ p)
  have hi := (isIntegral_and_exists_dense_isIso_restrict _ _ π _ hb
    (centre_support_ne_univ V J)).1
  have hp := isProper_of_isBlowupAlongIdealSheaf hb
  have hs := centre_smooth V J hJ
  have hc := Hironaka.hasSNCWith_nil_of_smooth ((ambient V).f ≫ₘ p) (centreIdeal V J)
  have hm := Hironaka.smooth_comp_of_isBlowup_nil hc hb
  let M : Source p :=
    { Y := W
      f := π ≫ₘ (ambient V).f
      smooth := by rw [Category.assoc]; exact hm
      compact := by rw [Category.assoc]; infer_instance
      qp := by rw [Category.assoc]; exact blowupPreservesQP k _ π _ hb (ambient V).qp }
  exact ⟨M, π, rfl, hb⟩

/-- Each irreducible component of the exceptional divisor is a prime on the
ambient blowup, with stalk ideal equal to that of the exceptional divisor there. -/
theorem exceptional_prime (hJ : Smooth (J.subschemeι ≫ₘ V.f ≫ₘ p)) {M : Source p}
    {π : M.Y ⟶ total V} (hπ : IsBlowupAlongIdealSheaf π (centreIdeal V J))
    (hover : π ≫ₘ (ambient V).f = M.f)
    (C : Set (exceptionalIdeal π (centreIdeal V J)).subscheme)
    (hC : C ∈ irreducibleComponents (exceptionalIdeal π (centreIdeal V J)).subscheme) :
    ∃ e : LogModel.Prime M,
      Set.range e.c.i = (exceptionalIdeal π (centreIdeal V J)).subschemeι '' C ∧
      ∀ t : e.c.D.Y, RingHom.ker (e.c.i.stalkMap t).hom =
        Hironaka.stalkIdeal (exceptionalIdeal π (centreIdeal V J)) (e.c.i t) := by
  have hs := centre_smooth V J hJ
  have hc := Hironaka.hasSNCWith_nil_of_smooth ((ambient V).f ≫ₘ p) (centreIdeal V J)
  have hE := Hironaka.isSmoothDivisor_exceptionalIdeal_nil hc hπ
  rw [← Category.assoc, hover] at hE
  exact H4.LM.IAS.one_piece _ hE C hC

#check @exists_ambient_blowup
#check @zero_strictTransform_iso
#check @exceptional_prime
#print axioms centre_comap_zero
#print axioms centreIdeal_eq_sup
#print axioms centre_smooth
#print axioms zero_strictTransform_iso
#print axioms exists_ambient_blowup
#print axioms exceptional_prime
end H4.LM.Corrected.Pencil.Deformation
end
