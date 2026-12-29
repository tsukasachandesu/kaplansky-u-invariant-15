import H4Eq8Cylinder

/-! # The inverse chart over the locus where the old ideal generates the exceptional ideal -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup
open H4.LM H4.LM.ProjectiveIdeal
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {P S T Q X Y : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {V : Source p} {J : V.Y.IdealSheafData} {π : X ⟶ total V}

/-- Even when the source is not affine, Cartier cancellation is valid on global sections. -/
theorem cartier_cancel [IsAffine Q] (I : Q.IdealSheafData) (a : Γ(Q,⊤))
    (ha : globalIdeal I = Ideal.span {a}) (b : S ⟶ Q)
    (hc : IsLocallyGeneratedByNonZeroDivisor (I.comap b)) {x y : Γ(S,⊤)}
    (e : b.appTop a * x = b.appTop a * y) : x = y := by
  apply Scheme.OpenCover.ext_elem _ _ S.affineCover
  intro i
  let u := S.affineCover.f i
  have hu : IsLocallyGeneratedByNonZeroDivisor (I.comap (u ≫ₘ b)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact hc.comap_of_isOpenImmersion _
  have he : globalIdeal (I.comap (u ≫ₘ b)) = Ideal.span {(u ≫ₘ b).appTop a} := by
    unfold globalIdeal at ha ⊢
    rw [Scheme.IdealSheafData.comap_ideal_top_eq_map_appTop,ha,Ideal.map_span,Set.image_singleton]
  change u.appTop x = u.appTop y
  apply sub_eq_zero.mp
  apply (mem_nonZeroDivisors_iff.mp (regular hu _ he)).1
  rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,mul_sub,← map_mul,← map_mul,e,sub_self]

theorem open_inverse (G : Y ⟶ X) (u : T ⟶ X) [IsOpenImmersion u] (F : T ⟶ Y)
    (h : F ≫ₘ G = u) (rigid : ∀ {Z : Scheme.{0}} (b c : Z ⟶ Y) [IsOpenImmersion b],
      b ≫ₘ G = c ≫ₘ G → b = c) : IsOpenImmersion F := by
  let L := pullback.lift F (𝟙 T) (h.trans (Category.id_comp u).symm)
  have hL : L ≫ₘ pullback.fst G u = F := pullback.lift_fst ..
  have hR : L ≫ₘ pullback.snd G u = 𝟙 T := pullback.lift_snd ..
  have : IsIso L := by
    refine ⟨⟨pullback.snd G u,hR,?_⟩⟩
    apply pullback.hom_ext
    · rw [Category.assoc,hL,Category.id_comp]
      exact (rigid _ _ (by rw [Category.assoc,h,pullback.condition])).symm
    rw [Category.assoc,hR,Category.comp_id,Category.id_comp]
  rw [← hL]; infer_instance

variable [IsAffine Q] {g : Y ⟶ V.Y} {j : Q ⟶ Y}

theorem cylinder_rigid (hy : IsBlowupAlongIdealSheaf g J) [IsOpenImmersion j]
    {a : Γ(Q,⊤)} (ha : globalIdeal (J.comap (j ≫ₘ g)) = Ideal.span {a})
    (B : Cylinder Q) (G : B.C ⟶ X) (hg : (G ≫ₘ π) ≫ₘ down V = B.r ≫ₘ j ≫ₘ g)
    (ht : Parameter (G ≫ₘ π) (B.r.appTop a * B.z)) (b c : S ⟶ B.C)
    [IsOpenImmersion b] (e : b ≫ₘ G = c ≫ₘ G) : b = c := by
  have hc : IsLocallyGeneratedByNonZeroDivisor ((J.comap (j ≫ₘ g)).comap (b ≫ₘ B.r)) := by
    rw [Scheme.IdealSheafData.comap_comp J j g]
    exact Hironaka.IsEffectiveCartier.comap_of_flat (hy.1.comap_of_isOpenImmersion j) (b ≫ₘ B.r)
  have er : b ≫ₘ B.r = c ≫ₘ B.r := by
    apply (cancel_mono j).mp
    have d : IsLocallyGeneratedByNonZeroDivisor (J.comap (((b ≫ₘ B.r) ≫ₘ j) ≫ₘ g)) := by
      rw [Category.assoc,Scheme.IdealSheafData.comap_comp]; exact hc
    apply hy.hom_ext_of_comp_eq d rfl
    simp only [Category.assoc]
    rw [← hg,Category.assoc G,← Category.assoc c,← Category.assoc b,e]
  apply B.ext _ _ er
  apply cartier_cancel _ _ ha _ hc
  have h1 := ht.comp b
  have h2 := ht.comp c
  rw [← Category.assoc,e,Category.assoc] at h1
  have eq := h1.unique h2
  rw [map_mul,map_mul] at eq
  rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
  have ea := congrArg (fun l => Scheme.Hom.appTop l a) er
  simp only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply] at ea
  rwa [← ea] at eq

theorem cylinder_inverse (hb : IsBlowupAlongIdealSheaf π (centreIdeal V J))
    (hy : IsBlowupAlongIdealSheaf g J) [IsOpenImmersion j]
    {a : Γ(Q,⊤)} (ha : globalIdeal (J.comap (j ≫ₘ g)) = Ideal.span {a})
    (B : Cylinder Q) (G : B.C ⟶ X) (hg : (G ≫ₘ π) ≫ₘ down V = B.r ≫ₘ j ≫ₘ g)
    (ht : Parameter (G ≫ₘ π) (B.r.appTop a * B.z))
    (u : T ⟶ X) [IsOpenImmersion u] (l : T ⟶ Q) (hl : (u ≫ₘ π) ≫ₘ down V = l ≫ₘ j ≫ₘ g)
    (w : Γ(T,⊤)) (hw : Parameter (u ≫ₘ π) (l.appTop a * w)) :
    ∃ F : T ⟶ B.C, IsOpenImmersion F ∧ F ≫ₘ G = u ∧ F ≫ₘ B.r = l ∧ F.appTop B.z = w := by
  obtain ⟨F,Fr,Fz⟩ := B.pair l w
  have e : F ≫ₘ G = u := by
    have hc : IsLocallyGeneratedByNonZeroDivisor ((centreIdeal V J).comap (u ≫ₘ π)) := by
      rw [Scheme.IdealSheafData.comap_comp]; exact hb.1.comap_of_isOpenImmersion _
    apply hb.hom_ext_of_comp_eq hc _ rfl
    have h := ht.comp F
    rw [map_mul,Fz,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,Fr] at h
    rw [Category.assoc]
    apply h.ext hw
    rw [Category.assoc,hg,← Category.assoc,Fr,hl]
  exact ⟨F,open_inverse G u F e (fun b c _ => cylinder_rigid hy ha B G hg ht b c),e,Fr,Fz⟩

/-- The schematic inverse image of the specified model is precisely `w = 0`.
Cancellation takes place on its open subscheme, not on a general test scheme. -/
theorem cylinder_fibre (hb : IsBlowupAlongIdealSheaf π (centreIdeal V J))
    (hy : IsBlowupAlongIdealSheaf g J) [IsOpenImmersion j]
    (i : Y ⟶ X) [IsClosedImmersion i] (hi : i ≫ₘ π = g ≫ₘ zeroSection V)
    {a : Γ(Q,⊤)} (ha : globalIdeal (J.comap (j ≫ₘ g)) = Ideal.span {a})
    (u : T ⟶ X) [IsOpenImmersion u] (l : T ⟶ Q) (hl : (u ≫ₘ π) ≫ₘ down V = l ≫ₘ j ≫ₘ g)
    (w : Γ(T,⊤)) (hw : Parameter (u ≫ₘ π) (l.appTop a * w)) :
    (∃ (B : Cylinder Q) (F : T ⟶ B.C), IsOpenImmersion F ∧ F ≫ₘ B.r = l) ∧
      i.ker.comap u = Scheme.IdealSheafData.ofIdealTop (Ideal.span {w}) := by
  obtain ⟨B⟩ := cylinder (j ≫ₘ g ≫ₘ V.f ≫ₘ p)
  have hc : IsLocallyGeneratedByNonZeroDivisor (J.comap (j ≫ₘ g)) := by
    rw [Scheme.IdealSheafData.comap_comp]; exact hy.1.comap_of_isOpenImmersion _
  obtain ⟨G,hg,ht⟩ := cylinder_map hb _ hc a ha B
  obtain ⟨F,hF,eF,Fr,Fz⟩ := cylinder_inverse hb hy ha B G hg ht u l hl w hw
  refine ⟨⟨B,F,hF,Fr⟩,?_⟩
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  apply H4.Work.T05.OnFiber.Compactification.Faces.ker_eq
  · let r := pullback.fst u i
    let s := pullback.snd u i
    have e : r ≫ₘ u ≫ₘ π = s ≫ₘ g ≫ₘ zeroSection V := by
      rw [← Category.assoc,show r ≫ₘ u = s ≫ₘ i from pullback.condition,Category.assoc,hi]
    have eg : (r ≫ₘ l) ≫ₘ j ≫ₘ g = s ≫ₘ g := by
      rw [Category.assoc,← hl,← Category.assoc,e,Category.assoc,Category.assoc,zeroSection_down,Category.comp_id]
    have hreg : IsLocallyGeneratedByNonZeroDivisor ((J.comap (j ≫ₘ g)).comap (r ≫ₘ l)) := by
      rw [← Scheme.IdealSheafData.comap_comp,eg,Scheme.IdealSheafData.comap_comp]
      exact hy.1.comap_of_isOpenImmersion _
    have eq := (hw.comp r).zero.mpr (by
      rw [e,Category.assoc,Category.assoc,← Category.assoc (zeroSection V),zeroSection_down,Category.id_comp])
    apply cartier_cancel _ _ ha _ hreg
    rw [mul_zero,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
    rw [map_mul] at eq
    exact eq
  intro R b hz
  have he := cylinder_zero hb _ hc a B G hg ht (j ≫ₘ i) (by rw [Category.assoc,hi,Category.assoc])
    (b ≫ₘ F) (by rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,Fz]; exact hz)
  rw [Category.assoc,eF,Category.assoc,← Category.assoc F,Fr] at he
  let c := pullback.lift b (b ≫ₘ l ≫ₘ j)
    (show b ≫ₘ u = (b ≫ₘ l ≫ₘ j) ≫ₘ i by simpa only [Category.assoc] using he)
  exact ⟨c,pullback.lift_fst ..,fun d hd => (cancel_mono (pullback.fst u i)).mp
    (hd.trans (pullback.lift_fst ..).symm)⟩

#print axioms cartier_cancel
#print axioms open_inverse
#print axioms cylinder_rigid
#print axioms cylinder_inverse
#print axioms cylinder_fibre
end H4.LM.Corrected.Pencil.Deformation
end
