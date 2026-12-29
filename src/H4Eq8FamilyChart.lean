import H4Eq8Endpoint

/-! # Reading the actual three kernels on a common bundle chart

Use the original point for the upper model, the two basis points for the
sections, and the transcendental point for comparisons of rational functions.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.LM.Segre H4.Stacks433
open H4.LM.ProjectiveIdeal H4.LM.ProjectiveBaseChange Hironaka
namespace H4.LM.Corrected.Pencil.Diagonal
open ImageChart Deformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k L : Type} [Field k] [Field L] {m n : ℕ} {P X S Y : Scheme.{0}}

open Homogeneous Scheme.IdealSheafData

theorem window_kernel [IsIntegral X] (i : X ⟶ Y) (j : S ⟶ Y) [IsOpenImmersion j]
    (x : Spec (.of L) ⟶ X) (hx : ∀ t, x t = genericPoint X)
    (t : Spec (.of L) ⟶ S) (e : t ≫ₘ j = x ≫ₘ i) :
    i.ker.comap j = t.ker := by
  have : IsDominant x := ((tfae_isDominant_of_isIntegral x).out 1 0).mp (hx _)
  have := IsSchemeTheoreticallyDominant.of_isDominant x
  have eq : (t ≫ₘ j).ker = i.ker := by rw [e,Scheme.Hom.ker_comp,x.ker_eq_bot,map_bot]
  have h : IsPullback t (𝟙 _) j (t ≫ₘ j) := .of_vert_isIso_mono ⟨by rw [Category.id_comp]⟩
  apply Scheme.IdealSheafData.ext
  funext U
  rw [← eq,ideal_comap_of_isOpenImmersion]
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _ h U).symm

variable {p : P ⟶ Spec (.of k)} {V D : Source p} [Algebra k L] {ρ : L →ₐ[k] L}
    {x : Spec (.of L) ⟶ V.Y}
variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    {s : Stage V D ρ x} {d : ℤ} {Q : Square s d} {M : Swept Q}

theorem Swept.same_point (M : Swept Q) (u v : Spec (.of L) ⟶ M.T)
    (h : u ≫ₘ M.π = v ≫ₘ M.π) {a : Idx s.n → L} (hu : Reads a (u ≫ₘ M.b))
    (hv : Reads a (v ≫ₘ M.b)) : u = v := by
  have := M.closed
  have e : u ≫ₘ M.b = v ≫ₘ M.b := by
    refine Homogeneous.hom_ext ?_ (hu.same.symm.trans hv.same)
    rw [Category.assoc,← M.eq,← Category.assoc,h,Category.assoc,Category.assoc,M.eq]
  rw [← cancel_mono (pullback.lift M.π M.b M.eq)]
  apply pullback.hom_ext <;> simp only [Category.assoc,pullback.lift_fst,pullback.lift_snd,h,e]

structure FamilyChart (M : Swept Q) (C : Sector Q) where
  j : C.line ⟶ M.T
  pb : IsPullback j C.down M.π C.W.ι
  expands : Homogeneous.Same (C.dir.expand C.down (std C.param)) (std (j ≫ₘ M.b))

variable {C : Sector Q}

theorem FamilyChart.upper_kernel (F : FamilyChart M C) (i : Q.A.Y ⟶ M.T)
    (eb : i ≫ₘ M.b = Q.π ≫ₘ s.g) (ep : Q.y ≫ₘ i ≫ₘ M.π = Q.z) :
    ∃ t : Spec (.of L) ⟶ C.line, t ≫ₘ C.down = C.u ∧
      Reads ![1,s.v C.r.2.val / s.v C.r.1.val] (t ≫ₘ C.param) ∧ i.ker.comap F.j = t.ker := by
  obtain ⟨t,et,ht⟩ := C.line_point ![1,s.v C.r.2.val / s.v C.r.1.val] 0 rfl
  have := IsOpenImmersion.of_isPullback F.pb.flip (inferInstance : IsOpenImmersion C.W.ι)
  refine ⟨t,et,ht,window_kernel i F.j Q.y Q.gy t ?_⟩
  have v := C.dir.toSplitRow.specialize F.expands t ht
  rw [et] at v
  have hv : Reads s.v ((t ≫ₘ F.j) ≫ₘ M.b) := by
    obtain ⟨a,_,ha,_⟩ := s.mix
    rw [Category.assoc]
    have q := C.dir.original C.ni C.nj s.row
    exact reads_from_same a ha (s.row.same.trans (q.same.symm.trans v))
  refine M.same_point _ _ ?_ hv ?_
  · rw [Category.assoc,F.pb.w,← Category.assoc,et,C.point,Category.assoc,ep]
  · rw [Category.assoc,eb,← Category.assoc,Q.lift]; exact s.row

theorem FamilyChart.end_kernel (F : FamilyChart M C) (l : Fin 2) (σ : Q.B.Y ⟶ M.T)
    (e : σ ≫ₘ M.π = 𝟙 _) (h : Reads (endRow s l) (Q.z ≫ₘ σ ≫ₘ M.b)) :
    ∃ t : Spec (.of L) ⟶ C.line, t ≫ₘ C.down = C.u ∧
      Reads (basisRow L l) (t ≫ₘ C.param) ∧ σ.ker.comap F.j = t.ker := by
  obtain ⟨t,et,ht⟩ := C.line_point (basisRow L l) l (by simp [basisRow])
  have := IsOpenImmersion.of_isPullback F.pb.flip (inferInstance : IsOpenImmersion C.W.ι)
  refine ⟨t,et,ht,window_kernel σ F.j Q.z Q.generic t ?_⟩
  have v := C.dir.toSplitRow.specialize F.expands t ht
  rw [et] at v
  have hv := C.at_end l v
  rw [← Category.assoc] at hv h
  exact M.same_point _ _ (by rw [Category.assoc,F.pb.w,← Category.assoc,et,C.point,
    Category.assoc,e,Category.comp_id]) hv h

theorem FamilyChart.parameter (F : FamilyChart M C) :
    ∃ t : Spec (.of (RatFunc L)) ⟶ C.line, t ≫ₘ F.j = M.z ∧
      (letI := C.line_integral; ∀ y, t y = genericPoint C.line) ∧
      t ≫ₘ C.down = Spec.map (CommRingCat.ofHom (algebraMap L (RatFunc L))) ≫ₘ C.u ∧
      Reads ![1,sweep s.v s.w C.r.2.val / sweep s.v s.w C.r.1.val] (t ≫ₘ C.param) := by
  have := C.integral
  have := C.line_integral
  have := M.closed
  have h := (IsPullback.of_hasPullback (projectiveMap k 1) C.base).flip
  obtain ⟨t,et,gt,ht⟩ := line_test h C.u C.generic C.ni C.nj C.r.1.property C.r.2.property
  have v := C.dir.toSplitRow.specialize F.expands t ht
  have hv := C.dir.swept C.ni C.nj _ et M.row
  have w : (t ≫ₘ F.j) ≫ₘ M.π = M.z ≫ₘ M.π := by
    rw [Category.assoc,F.pb.w,← Category.assoc,show t ≫ₘ C.down = _ from et,Category.assoc,C.point,M.base]
  have e : (t ≫ₘ F.j) ≫ₘ M.b = M.z ≫ₘ M.b := by
    refine Homogeneous.hom_ext ?_ ?_
    · rw [Category.assoc _ M.b,← M.eq,← Category.assoc,w,Category.assoc,Category.assoc,M.eq]
    · rw [Category.assoc]; exact v.symm.trans hv.same
  refine ⟨t,?_,gt,et,ht⟩
  rw [← cancel_mono (pullback.lift M.π M.b M.eq)]
  apply pullback.hom_ext
  · rw [Category.assoc _ _ (pullback.fst _ _),pullback.lift_fst,Category.assoc M.z,pullback.lift_fst,w]
  · rw [Category.assoc _ _ (pullback.snd _ _),pullback.lift_snd,Category.assoc M.z,pullback.lift_snd,e]

#print axioms window_kernel
#print axioms Swept.same_point
#print axioms FamilyChart.upper_kernel
#print axioms FamilyChart.end_kernel
#print axioms FamilyChart.parameter
end H4.LM.Corrected.Pencil.Diagonal
end
