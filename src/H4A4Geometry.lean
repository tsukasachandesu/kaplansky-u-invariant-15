import H4A4Atlas

/-! # 貼り合わせた射影束の滑らかさと幾何的整性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T06
open H4.LM (Line Source projectiveMap projectiveSpace)
open H4.Stacks433.Homogeneous
namespace H4.Stacks433.Cotangent
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

variable {k : Type} [Field k] {X P U V W Y Z T : Scheme.{0}} {n : ℕ}
    {p : X ⟶ Spec (.of k)}

section
open H4.LM.Segre H4.LM.ProjectiveBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem smooth_chart (k : Type) [Field k] (i : Fin (n+1)) :
    Smooth (chart k i ≫ₘ projectiveMap k n) := by
  let I := {a : Fin (n+1) // a ≠ i}
  let B := Spec (CommRingCat.of k)
  let S := Spec (.of (RingAt k i))
  let r := chart k i ≫ₘ projectiveMap k n
  let v : 𝔸(I; B) ⟶ B := 𝔸(I; B) ↘ B
  let g : S ⟶ 𝔸(I; B) := AffineSpace.homOfVector r (fun a : I => coord (𝟙 S) a.val)
  have gv : g ≫ₘ v = r := AffineSpace.homOfVector_over _ _
  let t := fun j : Fin (n+1) =>
    if h : j ≠ i then AffineSpace.coord B (⟨j,h⟩ : I) else 1
  have ti : t i = 1 := dif_neg (not_not.mpr rfl)
  let f := make v t ti
  have fr : f ≫ₘ r = v := make_base _ _ _
  have gf : g ≫ₘ f = 𝟙 _ := by
    apply chart_ext
    · change (g ≫ₘ f) ≫ₘ r = 𝟙 S ≫ₘ r
      rw [Category.assoc,fr,gv,Category.id_comp]
    intro j
    by_cases h : j = i
    · subst j; rw [coord_self,coord_self]
    rw [coord_comp,show coord f j = t j from coord_make ..]
    unfold t
    rw [dif_pos h]
    exact AffineSpace.homOfVector_appTop_coord r _ (⟨j,h⟩ : I)
  have fg : f ≫ₘ g = 𝟙 _ := by
    apply AffineSpace.hom_ext
    · change (f ≫ₘ g) ≫ₘ v = 𝟙 _ ≫ₘ v
      rw [Category.assoc,gv,fr,Category.id_comp]
    intro j
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,Scheme.Hom.id_appTop]
    rw [show g.appTop (AffineSpace.coord B j) = coord (𝟙 S) j.val from
      AffineSpace.homOfVector_appTop_coord r _ j]
    rw [← coord_comp,Category.comp_id,show coord f j.val = t j.val from coord_make ..]
    unfold t
    rw [dif_pos j.property]
    rfl
  have : IsIso g := ⟨f,gf,fg⟩
  have : Smooth v := by
    let e := AffineSpace.SpecIso I (CommRingCat.of k)
    have hv : Smooth (e.inv ≫ₘ v) := by
      unfold e v B
      rw [AffineSpace.SpecIso_inv_over]
      apply (HasRingHomProperty.Spec_iff (P:=@Smooth)).mpr
      exact RingHom.smooth_algebraMap.mpr
        (show Algebra.Smooth k (MvPolynomial I k) from ⟨inferInstance,inferInstance⟩)
    have hs := AlgebraicGeometry.smooth_comp e.hom (e.inv ≫ₘ v)
    rwa [Iso.hom_inv_id_assoc] at hs
  change Smooth r
  rw [← gv]
  exact AlgebraicGeometry.smooth_comp g v

theorem smooth_projective (k : Type) [Field k] (n : ℕ) : Smooth (projectiveMap k n) := by
  have : IsZariskiLocalAtSource (@Smooth.{0}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth.{0}) RingHom.Smooth inferInstance
  apply IsZariskiLocalAtSource.of_openCover (P:=@Smooth) (chartOpenCover k n)
  intro i
  exact smooth_chart k (n:=n) i
end

namespace Atlas
variable {q : P ⟶ Spec (.of k)} {i : P ⟶ X} {𝒰 : P.OpenCover.{0}}
    [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected] [Quiver.IsThin 𝒰.I₀] (A : Atlas p q i 𝒰 n)

instance smooth : Smooth A.π := by
  have := smooth_projective k n
  have : IsZariskiLocalAtSource (@Smooth.{0}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth.{0}) RingHom.Smooth inferInstance
  apply IsZariskiLocalAtSource.of_openCover (P:=@Smooth) A.glue.cover
  intro a
  change Smooth (A.chart a ≫ₘ A.π)
  rw [(A.locally a).w]
  have : Smooth (A.piece a).π :=
    inferInstanceAs (Smooth (pullback.snd (projectiveMap k n) (𝒰.f a ≫ₘ q)))
  have : Smooth (𝒰.f a) := SmoothOfRelativeDimension.smooth 0 _
  exact AlgebraicGeometry.smooth_comp _ _

instance geometric : GeometricallyIntegral A.π := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C:=Scheme.{0}) (IsIntegral ·) :=
    ⟨fun e h => have := h; IsIntegral.of_isIso e.hom⟩
  rw [geometricallyIntegral_iff,geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ x
  obtain ⟨a,y,hy⟩ := 𝒰.exists_eq (x (genericPoint (Spec (.of K))))
  have hr : Set.range x ⊆ Set.range (𝒰.f a) := by
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (genericPoint (Spec (.of K)))]
    exact ⟨y,hy⟩
  let u := IsOpenImmersion.lift (𝒰.f a) x hr
  have sq := (IsPullback.of_hasPullback (A.piece a).π u).paste_horiz (A.locally a)
  rw [show u ≫ₘ 𝒰.f a = x from IsOpenImmersion.lift_fac ..] at sq
  have : GeometricallyIntegral (A.piece a).π :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd (projectiveMap k n) (𝒰.f a ≫ₘ q)))
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd (A.piece a).π u)
  exact IsIntegral.of_isIso sq.isoPullback.hom

instance integral [IsIntegral P] [IsLocallyNoetherian P] : IsIntegral A.total :=
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian A.π

end Atlas
#print axioms smooth_projective
#print axioms Atlas.geometric

end H4.Stacks433.Cotangent
end
