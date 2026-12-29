import H4SeedGrGround

/-!
# 一般ファイバーと K₀ 上の対角 OGr を拡大したものとの同型

スカラー射と、T による座標変換後の部分束を分類する射を同時に保つ。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles.Diagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

abbrev embed : Spec (.of Symmetric.F) ⟶ initial := Spec.map (CommRingCat.ofHom Symmetric.embed)
abbrev extended := pullback embed groundMap
abbrev projection : extended ⟶ Spec (.of Symmetric.F) := pullback.fst _ _
abbrev forgetPlane : extended ⟶ scheme := pullback.snd _ _ ≫ groundPlane

theorem extended_points {Y : Scheme.{0}} (x : Y ⟶ Spec (.of Symmetric.F)) (v : Y ⟶ scheme) :
    orthogonal (diag x) v ↔
      ∃! f : Y ⟶ extended, (f ≫ projection) = x ∧ (f ≫ forgetPlane) = v := by
  have eq : diag x = form (x ≫ embed) := by
    unfold diag form
    congr 1
    funext i
    exact (H4.LM.Segre.read_spec x Symmetric.embed (Kap15.coeff₀ i)).symm
  rw [eq,ground_points]
  have h (f : Y ⟶ extended) (hf : (f ≫ projection) = x) (hv : (f ≫ forgetPlane) = v) :
      ((f ≫ pullback.snd _ _) ≫ groundMap) = (x ≫ embed) ∧
      ((f ≫ pullback.snd _ _) ≫ groundPlane) = v := by
    constructor
    · rw [Category.assoc,← pullback.condition,← Category.assoc]
      exact congrArg (fun z => z ≫ embed) hf
    · rw [Category.assoc]; exact hv
  constructor
  · rintro ⟨y,⟨hy,gy⟩,un⟩
    refine ⟨pullback.lift x y hy.symm,⟨pullback.lift_fst ..,?_⟩,?_⟩
    · rw [forgetPlane,← Category.assoc,pullback.lift_snd,gy]
    · rintro f ⟨hf,hv⟩
      apply pullback.hom_ext
      · rw [pullback.lift_fst]; exact hf
      · rw [pullback.lift_snd]; exact un _ (h f hf hv)
  · rintro ⟨f,⟨hf,hv⟩,un⟩
    refine ⟨_,h f hf hv,?_⟩
    rintro y ⟨hy,gy⟩
    have a := un (pullback.lift x y hy.symm)
      ⟨pullback.lift_fst ..,by rw [forgetPlane,← Category.assoc,pullback.lift_snd,gy]⟩
    rw [← a,pullback.lift_snd]

theorem diagonal_iso :
    ∃ e : fiber ≅ extended, (e.hom ≫ projection) = scalar ∧ (e.hom ≫ forgetPlane) = diagonalPlane := by
  have p : orthogonal (diag scalar) diagonalPlane := by
    have b : Moves (change scalar) originalPlane diagonalPlane :=
      (moves_exists (change scalar) (change_unit scalar) originalPlane).choose_spec.1
    intro T v i x eq
    exact (isotropic_iff scalar b).mp (atlas.universal_isotropic structureMap) v i x eq
  have t : orthogonal (diag projection) forgetPlane := by
    have b : orthogonal (form groundMap) groundPlane := ground_valid
    have a : form (pullback.snd embed groundMap ≫ groundMap) = diag projection := by
      rw [← pullback.condition]
      unfold diag form
      congr 1
      funext i
      exact H4.LM.Segre.read_spec projection Symmetric.embed (Kap15.coeff₀ i)
    intro T w i y h
    have k := b (w ≫ pullback.snd embed groundMap) i y (by rw [Category.assoc]; exact h)
    rw [← a,form_comp]
    rw [Scheme.Hom.comp_appTop] at k
    exact k
  obtain ⟨f,⟨fs,fg⟩,_⟩ := (extended_points _ _).mp p
  obtain ⟨b,⟨bs,bg⟩,_⟩ := (diagonal_points _ _).mp t
  refine ⟨⟨f,b,?_,?_⟩,fs,fg⟩
  · apply ((diagonal_points _ _).mp p).unique _
      ⟨Category.id_comp _,Category.id_comp _⟩
    rw [Category.assoc,Category.assoc,bs,bg,fs,fg]
    exact ⟨rfl,rfl⟩
  · apply ((extended_points _ _).mp t).unique _
      ⟨Category.id_comp _,Category.id_comp _⟩
    rw [Category.assoc,Category.assoc,fs,fg,bs,bg]
    exact ⟨rfl,rfl⟩

#check @diagonal_iso
#print axioms diagonal_iso
end H4.Generic.IncidenceChart.Gr
end
