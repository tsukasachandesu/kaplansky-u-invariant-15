import H4TowerPlaneAffine
import H4SeedFree

/-! # 普遍入射の射影の滑らかさ
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Bertini
local infixr:80 " ≫ₐᵗ " => CategoryStruct.comp
namespace Axes
open Shift
variable {L : Line X} (A : Axes L) {g : Y ⟶ family X} [IsClosedImmersion g]
    (cut : Spread.IsZeroScheme g A.universal.eqs)

include cut in
theorem charts (t : Y) :
    ∃ (i : Ix) (U : X.Opens), (g ≫ₐᵗ π X) t ∈ U ∧
      ∃ h : AffineSpace (Free i) U.toScheme ⟶ Y,
        IsPullback h (AffineSpace (Free i) U.toScheme ↘ U.toScheme) (g ≫ₐᵗ π X) U.ι := by
  have z := (A.factors cut g).mp ⟨𝟙 _,Category.id_comp _⟩ t
  let B := (A.pull (g ≫ₐᵗ π X)).turn (coord g)
  obtain ⟨i,hi⟩ := B.nz t (fun j h => h.ne_zero (z.2 j))
  exact ⟨i,A.affine_chart cut i ((read_unit _ _ _).mp hi)⟩

theorem on_chart {U : X.Opens} {f : Y ⟶ X} {a : Z ⟶ Y} {b : Z ⟶ U.toScheme}
    (sq : IsPullback a b f U.ι) {t : Y} (ht : f t ∈ U) :
    t ∈ Set.range a := by
  have h : t ∈ Set.range (pullback.fst f U.ι) := by
    rw [Scheme.Pullback.range_fst,U.range_ι]
    exact ht
  obtain ⟨u,rfl⟩ := h
  exact ⟨sq.isoPullback.inv u,by rw [← Scheme.Hom.comp_apply,sq.isoPullback_inv_fst]⟩

/-- Smoothness of an arbitrary finite affine space over a scheme over a field.
Uses the same reduction to the polynomial algebra as CoordinateProjection. -/
theorem affine_smooth (I : Type) [Finite I] (p : X ⟶ Spec (.of k)) :
    Smooth (AffineSpace I X ↘ X) := by
  apply MorphismProperty.of_isPullback (P:=@Smooth) (AffineSpace.isPullback_map (n:=I) p)
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=@Smooth) (AffineSpace.SpecIso I (.of k)).inv,
    AffineSpace.SpecIso_inv_over]
  have hs : Algebra.Smooth k (MvPolynomial I k) := ⟨inferInstance,inferInstance⟩
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr hs)

include cut in
theorem smooth_projection (p : X ⟶ Spec (.of k)) : Smooth (g ≫ₐᵗ π X) := by
  choose i U hU h sq using A.charts cut
  have ho (t : Y) : IsOpenImmersion (h t) :=
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) (sq t).flip inferInstance
  let V : Y.OpenCover := Scheme.Cover.mkOfCovers Y
    (fun t => AffineSpace (Free (i t)) (U t).toScheme) h
    (fun t => ⟨t,on_chart (sq t) (hU t)⟩) (fun t => ho t)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P:=@Smooth) V).mpr
  intro t
  change Smooth (h t ≫ₐᵗ g ≫ₐᵗ π X)
  rw [(sq t).w]
  have := affine_smooth (Free (i t)) ((U t).ι ≫ₐᵗ p)
  infer_instance
end Axes

#print axioms Axes.charts
#print axioms Axes.affine_smooth
#print axioms Axes.smooth_projection
end H4.Stacks433.Plane
end
