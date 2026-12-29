import H4Eq8QuadraticCut

/-! # Endpoint ideals and restriction of the quadratic equation to the zero section -/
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

open Polynomial

theorem zero_defines {A : Type} [CommRing A] (φ : A →+* L) (inj : Function.Injective φ) :
    Equation.Defines φ 0 Polynomial.X := by
  unfold Equation.Defines
  ext g
  rw [RingHom.mem_ker,coe_eval₂RingHom,eval₂_eq_eval_map,eval_zero_map,
    Ideal.mem_span_singleton,X_dvd_iff,coeff_zero_eq_eval_zero]
  exact ⟨fun h => inj (h.trans (map_zero φ).symm),fun h => by rw [h,map_zero]⟩

theorem absent_kernel (x : Spec (.of L) ⟶ X) {U : X.Opens} (hu : IsAffineOpen U)
    (h : ∀ t, x t ∉ U) : x.ker.ideal ⟨U,hu⟩ = ⊤ := by
  have e : x ⁻¹ᵁ U = ⊥ := bot_unique (fun t ht => (h t ht).elim)
  have : Subsingleton Γ(Spec (.of L),x ⁻¹ᵁ U) := by rw [e]; infer_instance
  rw [Scheme.Hom.ker_apply]
  exact top_unique (fun _ _ => RingHom.mem_ker.mpr (Subsingleton.elim _ _))

variable {p : P ⟶ Spec (.of k)} {V D : Source p} [Algebra k L] {ρ : L →ₐ[k] L}
    {x : Spec (.of L) ⟶ V.Y}
variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    {s : Stage V D ρ x} {d : ℤ} {Q : Square s d} {M : Swept Q} {C : Sector Q}

theorem Sector.misses (C : Sector Q) {t : Spec (.of L) ⟶ C.line} {l j : Fin 2} (ne : l ≠ j)
    (hr : Reads (basisRow L l) (t ≫ₘ C.param)) : ∀ z, t z ∉ C.chartOpen j := by
  intro z hz
  have h : ⊤ ≤ (t ≫ₘ C.param) ⁻¹ᵁ window k j := by
    intro a _
    rw [Subsingleton.elim a z]
    exact hz.2
  exact (hr j h).1 (by simp [basisRow,Ne.symm ne])

theorem FamilyChart.end_equation (F : FamilyChart M C) (l j : Fin 2) (ne : l ≠ j)
    (σ : Q.B.Y ⟶ M.T) (e : σ ≫ₘ M.π = 𝟙 _) (h : Reads (endRow s l) (Q.z ≫ₘ σ ≫ₘ M.b)) :
    (σ.ker.comap F.j).ideal ⟨C.chartOpen l,C.chart_affine l⟩ = Ideal.span {C.variableOn l j} ∧
    (σ.ker.comap F.j).ideal ⟨C.chartOpen j,C.chart_affine j⟩ = ⊤ := by
  obtain ⟨t,et,ht,ke⟩ := F.end_kernel l σ e h
  have := C.integral
  have : IsAffine C.W.toScheme := C.affine
  have h₀ := zero_defines _ (point_injective C.u C.generic (isAffineOpen_top _) le_top)
  have q := C.line_equation t et ht ne (by simp [basisRow]) (F := Polynomial.X)
    (by simp only [basisRow,if_neg (Ne.symm ne),zero_div]; exact h₀)
  rw [ke]
  rw [eval₂_X] at q
  exact ⟨q,absent_kernel t _ (C.misses ne ht)⟩

theorem FamilyChart.zero_local (F : FamilyChart M C)
    (σ : Q.B.Y ⟶ M.T) (e : σ ≫ₘ M.π = 𝟙 _) (h : Reads (endRow s 0) (Q.z ≫ₘ σ ≫ₘ M.b)) :
    ∃ (r : C.W.toScheme ⟶ C.line) (hr : ⊤ ≤ r ⁻¹ᵁ C.chartOpen 0),
      r ≫ₘ F.j = C.W.ι ≫ₘ σ ∧ r ≫ₘ C.down = 𝟙 _ ∧
      (r.appLE _ ⊤ hr).hom (C.variableOn 0 1) = 0 := by
  have := C.integral
  have : IsAffine C.W.toScheme := C.affine
  have := IsOpenImmersion.of_isPullback F.pb.flip (inferInstance : IsOpenImmersion C.W.ι)
  let r := F.pb.lift (C.W.ι ≫ₘ σ) (𝟙 _) (by rw [Category.assoc,e,Category.comp_id,Category.id_comp])
  have er : r ≫ₘ F.j = C.W.ι ≫ₘ σ := F.pb.lift_fst ..
  have dr : r ≫ₘ C.down = 𝟙 _ := F.pb.lift_snd ..
  have h₁ : Reads (basisRow L 0) ((C.u ≫ₘ r) ≫ₘ C.param) := by
    obtain ⟨t,et,ht⟩ := C.line_point (basisRow L 0) 0 (by simp [basisRow])
    have v := C.dir.toSplitRow.specialize F.expands t ht
    rw [et] at v
    have hv := C.at_end 0 v
    rw [← Category.assoc] at hv h
    have eq : t ≫ₘ F.j = Q.z ≫ₘ σ := M.same_point _ _ (by rw [Category.assoc,F.pb.w,
      ← Category.assoc,et,C.point,Category.assoc,e,Category.comp_id]) hv h
    have re : C.u ≫ₘ r = t := by rw [← cancel_mono F.j,Category.assoc,er,← Category.assoc,C.point,eq]
    rw [re]; exact ht
  have hr : ⊤ ≤ r ⁻¹ᵁ C.chartOpen 0 := by
    intro z _
    obtain ⟨i,hi⟩ := window_cover (C.param (r z))
    have hm : r z ∈ C.chartOpen i := ⟨trivial,hi⟩
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl|rfl
    · exact hm
    · have q := ((genericPoint_specializes z).map r.continuous).mem_open (C.chartOpen 1).isOpen hm
      exact (C.misses (by decide : (0 : Fin 2) ≠ 1) h₁ (IsLocalRing.closedPoint L)
        (by rw [Scheme.Hom.comp_apply,C.generic]; exact q)).elim
  refine ⟨r,hr,er,dr,?_⟩
  apply point_injective C.u C.generic (isAffineOpen_top _) le_top
  rw [map_zero,atPoint_comp C.u r hr le_top]
  unfold Sector.variableOn
  rw [atPoint_comp _ C.param inf_le_right,h₁ _ _ |>.2]
  simp [basisRow]

theorem FamilyChart.zero_restrict (F : FamilyChart M C)
    (σ : Q.B.Y ⟶ M.T) (e : σ ≫ₘ M.π = 𝟙 _) (h : Reads (endRow s 0) (Q.z ≫ₘ σ ≫ₘ M.b))
    (I : M.T.IdealSheafData) (a b : Γ(C.W.toScheme,⊤))
    (eq : (I.comap F.j).ideal ⟨C.chartOpen 0,C.chart_affine 0⟩ = Ideal.span {C.formOn 0 1 a b})
    (l : Fin 2) :
    ((I.comap σ).comap M.π |>.comap F.j).ideal ⟨C.chartOpen l,C.chart_affine l⟩ =
      Ideal.span {C.coeffOn l a} := by
  obtain ⟨r,hr,er,dr,ev⟩ := F.zero_local σ e h
  have : IsAffine C.W.toScheme := C.affine
  have ec : C.down.appLE ⊤ (C.chartOpen 0) inf_le_left ≫ₘ r.appLE _ ⊤ hr = 𝟙 _ := by
    rw [Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_top_top,dr,Scheme.Hom.id_appTop]
  have ea : (r.appLE _ ⊤ hr).hom (C.coeffOn 0 a) = a := congr($(ec).hom a)
  rw [← Scheme.IdealSheafData.comap_comp,F.pb.w,Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp I C.W.ι σ,← er,Scheme.IdealSheafData.comap_comp]
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ C.down ⟨⊤,isAffineOpen_top _⟩ _ inf_le_left,
    Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ r ⟨_,C.chart_affine 0⟩ _ hr,eq,
    Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton]
  unfold Sector.formOn
  rw [map_sub,map_mul,map_pow,ev,ea]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero]

#print axioms zero_defines
#print axioms absent_kernel
#print axioms FamilyChart.end_equation
#print axioms FamilyChart.zero_local
#print axioms FamilyChart.zero_restrict
end H4.LM.Corrected.Pencil.Diagonal
end
