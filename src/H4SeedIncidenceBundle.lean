import H4SeedGluing
import H4SeedTransport

/-!
# 入射多様体の二つの射

局所完全列を与えた G 上に Z を構成する。Z → G は平坦で階数 99、
Z → S は各座標上の普遍対称行列から定める。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
namespace H4.Generic.IncidenceChart.Atlas
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal H4.LM.Segre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {G : Scheme.{0}} {𝒰 : G.OpenCover.{0}} [Category.{0} 𝒰.I₀] [𝒰.LocallyDirected]
  [Quiver.IsThin 𝒰.I₀] (a : Atlas 𝒰) (s : G ⟶ Spec (.of ℚ))

theorem rank : Rank a.bundle 99 := by
  intro k _ f
  obtain ⟨i,y,hy⟩ := 𝒰.exists_eq (f (genericPoint (Spec (.of k))))
  have hr : Set.range f ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (genericPoint (Spec (.of k)))]
    exact ⟨y,hy⟩
  let u := IsOpenImmersion.lift (𝒰.f i) f hr
  have h := ((AffineSpace.isPullback_map (n:=Coord) u).paste_horiz (a.locally i).flip).flip
  rw [show (u ≫ 𝒰.f i) = f from IsOpenImmersion.lift_fac ..] at h
  let r := MvPolynomial.renameEquiv k (Fintype.equivFinOfCardEq coord_card)
  exact ⟨h.isoPullback.symm ≪≫ AffineSpace.SpecIso Coord (.of k) ≪≫
    (Scheme.Spec.mapIso r.toRingEquiv.toCommRingCatIso.op).symm⟩

private theorem chart_property (P : MorphismProperty Scheme.{0})
    [IsZariskiLocalAtTarget P] (h : ∀ i, P (proj (𝒰.X i))) : P a.bundle := by
  apply IsZariskiLocalAtTarget.of_openCover 𝒰
  intro i
  change P (pullback.snd a.bundle (𝒰.f i))
  have b := (a.locally i).flip
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=P) b.isoPullback.hom,
    b.isoPullback_hom_snd]
  exact h i

instance fp : LocallyOfFinitePresentation a.bundle :=
  a.chart_property _ fun _ => inferInstanceAs (LocallyOfFinitePresentation (𝔸(Coord; _) ↘ _))

instance affine : IsAffineHom a.bundle :=
  a.chart_property _ fun _ => inferInstanceAs (IsAffineHom (𝔸(Coord; _) ↘ _))

instance flat : Flat a.bundle := by
  apply a.chart_property
  intro i
  apply MorphismProperty.of_isPullback (P:=@Flat)
    (AffineSpace.isPullback_map (n:=Coord) (𝒰.X i).toSpecΓ)
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=@Flat)
    (AffineSpace.SpecIso Coord Γ(𝒰.X i, ⊤)).inv,AffineSpace.SpecIso_inv_over]
  exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

instance totalNoetherian [AlgebraicGeometry.IsNoetherian G] :
    AlgebraicGeometry.IsNoetherian a.total := noeth a.bundle

def localMatrix (i : 𝒰.I₀) : Space (𝒰.X i) ⟶ Spec (.of Symmetric.Base) :=
  write (MvPolynomial.eval₂Hom (H4.LM.Segre.read (proj _ ≫ 𝒰.f i ≫ s))
    (fun j : Symmetric.Entries => universalForm (a.plane i).split j.val.1 j.val.2))

omit [Quiver.IsThin 𝒰.I₀] in
theorem local_entry (i : 𝒰.I₀) (j : Symmetric.Entries) :
    H4.LM.Segre.read (a.localMatrix s i) (MvPolynomial.X j) =
      universalForm (a.plane i).split j.val.1 j.val.2 := by
  rw [localMatrix,read_write,MvPolynomial.eval₂Hom_X']

/-- 一般対称行列 A の 120 変数を記録する射。 -/
def parameters : a.total ⟶ Spec (.of Symmetric.Base) :=
  colimit.desc a.glue.functor {
    pt := Spec (.of Symmetric.Base)
    ι := {
      app := a.localMatrix s
      naturality := by
        intro i j v
        change (LocalPlane.change (a.agree v) ≫ a.localMatrix s j) = (a.localMatrix s i ≫ 𝟙 _)
        rw [Category.comp_id]
        apply read_mono
        refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
        intro t
        rw [read_comp,local_entry,local_entry]
        exact congrArg (fun m => m t.val.1 t.val.2) (LocalPlane.change_form (a.agree v)) } }

theorem parameters_chart (i : 𝒰.I₀) : (a.chart i ≫ a.parameters s) = a.localMatrix s i :=
  colimit.ι_desc _ _

#print axioms rank
#print axioms flat
#print axioms parameters_chart
end H4.Generic.IncidenceChart.Atlas
end
