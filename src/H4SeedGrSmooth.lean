import H4SeedRegularIAS
import H4SeedGrChow
import H4SeedGrComparison

/-! # 一般対称形式と初期対角形式の OGr の滑らかさ
入射束の正則性を平坦前埋め込みで一般ファイバーに移し、完全体上の
局所判定と忠実平坦降下を用いる。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles.Diagonal H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 430000

private theorem reg_open {X : Scheme.{0}} {R : Type} [CommRing R] [IsRegularRing R]
    (f : X ⟶ Spec (.of R)) [IsOpenImmersion f] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  let e := (Spec.stalkIso (.of R) (f x)).symm ≪≫ asIso (f.stalkMap x)
  exact IsRegularLocalRing.of_ringEquiv e.commRingCatIsoToRingEquiv

private theorem reg_local (i : cover.I₀) (z : Space (cover.X i)) :
    IsRegularLocalRing ((Space (cover.X i)).presheaf.stalk z) := by
  let R := MvPolynomial (W × U) ℚ
  let t := part i ≫ (AffineSpace.SpecIso (W × U) (.of ℚ)).hom
  have : IsOpenImmersion (part i) := inferInstanceAs
    (IsOpenImmersion (show Index × chart.Opens from i).2.ι)
  have : IsOpenImmersion t := by unfold t; infer_instance
  have : IsOpenImmersion (AffineSpace.map Coord t) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (AffineSpace.isPullback_map (n:=Coord) t).flip ‹_›
  exact reg_open (R:=MvPolynomial Coord R)
    (AffineSpace.map Coord t ≫ (AffineSpace.SpecIso Coord (.of R)).hom) z

theorem regular_total (z : atlas.total) :
    IsRegularLocalRing (atlas.total.presheaf.stalk z) := by
  obtain ⟨i,y,hy⟩ := cover.exists_eq (atlas.bundle z)
  let b := atlas.locally i
  have hz : z ∈ Set.range (pullback.snd (cover.f i) atlas.bundle) := by
    rw [Scheme.Pullback.range_snd]
    exact ⟨y,hy⟩
  obtain ⟨w,rfl⟩ := hz
  let u := b.isoPullback.inv w
  have hu : atlas.chart i u = pullback.snd (cover.f i) atlas.bundle w := by
    rw [← Scheme.Hom.comp_apply,b.isoPullback_inv_snd]
  rw [← hu]
  have : IsOpenImmersion (atlas.chart i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) b inferInstance
  have := reg_local i u
  exact IsRegularLocalRing.of_ringEquiv
    (asIso ((atlas.chart i).stalkMap u)).symm.commRingCatIsoToRingEquiv

instance smooth_gr : Smooth structureMap := by
  apply RegularIAS.smooth_of_regular_stalks
  intro z
  obtain ⟨i,x,rfl⟩ := data.ι_jointly_surjective z
  have := reg_open (R:=MvPolynomial (W × U) ℚ) (AffineSpace.SpecIso (W × U) (.of ℚ)).hom x
  exact IsRegularLocalRing.of_ringEquiv
    (asIso ((ι i).stalkMap x)).symm.commRingCatIsoToRingEquiv

instance smooth_fiber : Smooth (genericMap π) := by
  apply RegularIAS.smooth_of_regular_stalks
  intro x
  have := Generic.stalkIso (inclusion π) x
  have := regular_total (inclusion π x)
  exact IsRegularLocalRing.of_ringEquiv (asIso ((inclusion π).stalkMap x)).commRingCatIsoToRingEquiv

theorem fpqc_field {K L : Type} [Field K] [Field L] (u : K →+* L) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
      (Spec.map (CommRingCat.ofHom u)) := by
  refine ⟨⟨?_,?_⟩,by infer_instance⟩
  · exact ⟨fun _ => ⟨genericPoint _,Subsingleton.elim _ _⟩⟩
  · rw [Flat.SpecMap_iff]
    letI := u.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr inferInstance

instance smooth_ground : Smooth groundMap := by
  obtain ⟨e,he,_⟩ := diagonal_iso
  have : Smooth projection := by
    rw [← MorphismProperty.cancel_left_of_respectsIso (P:=@Smooth) e.hom,he]
    exact smooth_fiber
  exact MorphismProperty.of_pullback_fst_of_descendsAlong (P:=@Smooth) (fpqc_field Symmetric.embed) this

instance compact_ground : QuasiCompact groundMap := by
  have : QuasiCompact π := by infer_instance
  exact inferInstanceAs (QuasiCompact (pullback.fst diagonalMap π))

#print axioms smooth_fiber
#print axioms smooth_ground
#print axioms compact_ground
end H4.Generic.IncidenceChart.Gr
end
