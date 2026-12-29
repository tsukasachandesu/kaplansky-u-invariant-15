import H4A5Equation

/-! # A5　局所環のスペクトルによる閉埋め込みの判定 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000


open H4.Generic Hironaka Topology IsLocalRing
namespace Conormal
variable {k : Type} [Field k] {n m : ℕ}

variable {X Y T : Scheme.{0}} {R : CommRingCat.{0}} [IsLocalRing R]

abbrev center (R : CommRingCat.{0}) [IsLocalRing R] : Spec R := closedPoint R

theorem ker_center (f : Spec R ⟶ X) :
    RingHom.ker (Scheme.stalkClosedPointTo f).hom =
      RingHom.ker (f.stalkMap (center R)).hom := by
  ext a
  simp only [RingHom.mem_ker]
  change (stalkClosedPointIso R).hom.hom ((f.stalkMap (center R)).hom a) = 0 ↔ _
  rw [← map_zero (stalkClosedPointIso R).hom.hom]
  exact (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso R).hom).injective.eq_iff

/-- 任意の真のイデアルを、局所スキームからの射の茎写像の核として扱う。 -/
theorem local_test (P : ∀ x : X, Ideal (LocalRing x) → Prop)
    (h : ∀ (R : CommRingCat.{0}) [IsLocalRing R] (f : Spec R ⟶ X),
      P (f (center R)) (RingHom.ker (f.stalkMap (center R)).hom))
    (x : X) (I : Ideal (LocalRing x)) (hi : I ≠ ⊤) : P x I := by
  let φ := Ideal.Quotient.mk I
  have : Nontrivial (LocalRing x ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hi
  have := IsLocalRing.of_surjective' φ Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective φ Ideal.Quotient.mk_surjective
  let S := CommRingCat.of (LocalRing x ⧸ I)
  have all (a : Σ y : X, {u : LocalRing y ⟶ S // IsLocalHom u.hom}) :
      P a.1 (RingHom.ker a.2.1.hom) := by
    obtain ⟨f,rfl⟩ := (SpecToEquivOfLocalRing X S).surjective a
    change P (f (center S)) (RingHom.ker (Scheme.stalkClosedPointTo f).hom)
    rw [ker_center]
    exact h S f
  have w : P x (RingHom.ker φ) := all ⟨x,CommRingCat.ofHom φ,inferInstance⟩
  rwa [show RingHom.ker φ = I from Ideal.mk_ker] at w

def Lies (i : Y ⟶ X) (x : X) (I : Ideal (LocalRing x)) : Prop :=
  ∃ y : Y, ∃ e : i y = x, (e ▸ RingHom.ker (i.stalkMap y).hom : Ideal (LocalRing x)) ≤ I

theorem factor (i : Y ⟶ X) [IsClosedImmersion i] (f : Spec R ⟶ X)
    (h : Lies i (f (center R)) (RingHom.ker (f.stalkMap (center R)).hom)) :
    ∃ g : Spec R ⟶ Y, g ≫ₘ i = f := by
  rw [← ker_center] at h
  have aux (x : X) (a : LocalRing x ⟶ R) (ha : Lies i x (RingHom.ker a.hom)) :
      ∃ g : Spec R ⟶ Y, g ≫ₘ i = Spec.map a ≫ₘ X.fromSpecStalk x := by
    obtain ⟨y,rfl,hy⟩ := ha
    obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp (i.stalkMap_surjective y)
    let b := (i.stalkMap y).hom.liftOfRightInverse s hs ⟨a.hom,hy⟩
    have eq : i.stalkMap y ≫ₘ CommRingCat.ofHom b = a := by
      exact CommRingCat.hom_ext ((i.stalkMap y).hom.liftOfRightInverse_comp s hs ⟨a.hom,hy⟩)
    refine ⟨Spec.map (CommRingCat.ofHom b) ≫ₘ Y.fromSpecStalk y,?_⟩
    rw [Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk,← Spec.map_comp_assoc,eq]
  obtain ⟨g,hg⟩ := aux _ (Scheme.stalkClosedPointTo f) h
  exact ⟨g,hg.trans (Scheme.Spec_stalkClosedPointTo_fromSpecStalk f)⟩

#print axioms local_test
#print axioms factor
end Conormal
end H4.Stacks433.A5
end
