import H4Eq8FamilyChart

/-! # Actual quadratic equations of the upper model on both product charts

Orient the two equations by parity, not by the nonvanishing square. Neither
coefficient has to be a unit throughout the base.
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

open Polynomial

theorem defines_map {A B : Type} [CommRing A] [CommRing B] {u : A →+* L} {v : B →+* L}
    (f : A →+* B) (hf : Function.Surjective f) (e : v.comp f = u) {z : L} {F : Polynomial A}
    (he : Equation.Defines u z F) : Equation.Defines v z (F.map f) := by
  have h : Ideal.comap (mapRingHom f) (RingHom.ker (eval₂RingHom v z)) = Ideal.span {F} := by
    rw [← he]
    ext g
    rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
    change eval₂ v z (g.map f) = 0 ↔ eval₂ u z g = 0
    rw [eval₂_map,e]
  unfold Equation.Defines
  rw [← Ideal.map_comap_of_surjective (mapRingHom f) (map_surjective f hf)
    (RingHom.ker (eval₂RingHom v z)),h,Ideal.map_span,Set.image_singleton]
  rfl

def quadEq {A : Type} [CommRing A] (a b : A) : Polynomial A :=
  Polynomial.C a - Polynomial.C b * Polynomial.X^2

theorem orient_quad {A : Type} [CommRing A] {u : A →+* L} {z : L} {c : A}
    (h : Equation.Defines u z (Polynomial.X^2 - Polynomial.C c)) :
    Equation.Defines u z (quadEq c 1) := by
  unfold Equation.Defines quadEq
  rw [map_one,one_mul,← neg_sub,Ideal.span_singleton_neg]; exact h

theorem orient_reverse {A : Type} [CommRing A] {u : A →+* L} {z : L} {c : A}
    (h : Equation.Defines u z (1 - Polynomial.C c * Polynomial.X^2)) :
    Equation.Defines u z (quadEq 1 c) := by
  rw [quadEq,map_one]; exact h

variable {p : P ⟶ Spec (.of k)} {V D : Source p} [Algebra k L] {ρ : L →ₐ[k] L}
    {x : Spec (.of L) ⟶ V.Y}
variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    {s : Stage V D ρ x} {d : ℤ} {Q : Square s d}

abbrev Sector.oddRatio (C : Sector Q) := s.v C.r.2.val / s.v C.r.1.val

theorem Sector.form_pivot (C : Sector Q) :
    ∃ a b : Γ(C.W.toScheme,⊤), (a = 1 ∨ b = 1) ∧
      atPoint C.u ⊤ le_top a = atPoint C.u ⊤ le_top b * C.oddRatio ^ 2 ∧
      Equation.Defines (atPoint C.u ⊤ le_top) C.oddRatio (quadEq a b) ∧
      Equation.Defines (atPoint C.u ⊤ le_top) C.oddRatio⁻¹ (quadEq b a) := by
  let f := C.W.topIso.inv.hom
  have hf : Function.Surjective f := fun v => ⟨C.W.topIso.hom.hom v,CommRingCat.inv_hom_apply _ _⟩
  have e : (atPoint C.u ⊤ le_top).comp f = atPoint Q.z _ C.hp := by
    ext v
    have t := atPoint_comp C.u C.W.ι (U := C.W) (V := ⊤) (fun y _ => y.property) le_top v
    simp only [EulerGeometry.Affine.open_top,C.point] at t
    exact t
  have h := defines_map f hf e C.finite
  have r := defines_map f hf e C.reverse
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    Polynomial.map_one,Polynomial.map_mul] at h r
  have ec : atPoint C.u ⊤ le_top (f C.c) = (s.v C.j / s.v C.i)^2 :=
    (DFunLike.congr_fun e C.c).trans C.coeff
  rcases C.align with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [← hi,← hj] at h r ec
    exact ⟨f C.c,1,Or.inr rfl,by rw [map_one,one_mul]; exact ec,orient_quad h,orient_reverse r⟩
  · rw [← hi,← hj,← inv_div] at h r ec
    rw [inv_inv] at r
    refine ⟨1,f C.c,Or.inl rfl,?_,orient_reverse r,orient_quad h⟩
    have n := div_ne_zero C.nj C.ni
    rw [map_one,ec,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 n)]

theorem Sector.form (C : Sector Q) :
    ∃ a b : Γ(C.W.toScheme,⊤),
      atPoint C.u ⊤ le_top a = atPoint C.u ⊤ le_top b * C.oddRatio ^ 2 ∧
      Equation.Defines (atPoint C.u ⊤ le_top) C.oddRatio (quadEq a b) ∧
      Equation.Defines (atPoint C.u ⊤ le_top) C.oddRatio⁻¹ (quadEq b a) := by
  obtain ⟨a,b,_,h⟩ := C.form_pivot
  exact ⟨a,b,h⟩

abbrev Sector.chartOpen (C : Sector Q) (i : Fin 2) : C.line.Opens :=
  C.down ⁻¹ᵁ ⊤ ⊓ C.param ⁻¹ᵁ window k i

theorem Sector.chart_affine (C : Sector Q) (i : Fin 2) : IsAffineOpen (C.chartOpen i) := by
  have : IsAffine C.W.toScheme := C.affine
  exact ImageChart.affine (IsPullback.of_hasPullback (projectiveMap k 1) C.base).flip
    (isAffineOpen_top _) ((isAffineOpen_top _).image_of_isOpenImmersion (chart k i)) rfl

abbrev Sector.coeffOn (C : Sector Q) (i : Fin 2) :=
  (C.down.appLE ⊤ (C.chartOpen i) inf_le_left).hom

abbrev Sector.variableOn (C : Sector Q) (i j : Fin 2) :=
  (C.param.appLE (window k i) (C.chartOpen i) inf_le_right).hom (ImageChart.ratio k i j)

abbrev Sector.formOn (C : Sector Q) (i j : Fin 2) (a b : Γ(C.W.toScheme,⊤)) :=
  C.coeffOn i a - C.coeffOn i b * C.variableOn i j ^ 2

variable {M : Swept Q} {C : Sector Q}

theorem Sector.line_equation (C : Sector Q) (t : Spec (.of L) ⟶ C.line) (et : t ≫ₘ C.down = C.u)
    {v : Fin 2 → L} (hr : Reads v (t ≫ₘ C.param)) {i j : Fin 2} (ne : i ≠ j) (hi : v i ≠ 0)
    {F : Polynomial Γ(C.W.toScheme,⊤)} (ker : Equation.Defines (atPoint C.u ⊤ le_top) (v j / v i) F) :
    t.ker.ideal ⟨C.chartOpen i,C.chart_affine i⟩ = Ideal.span {eval₂ (C.coeffOn i) (C.variableOn i j) F} := by
  have : IsAffine C.W.toScheme := C.affine
  refine line_ideal (IsPullback.of_hasPullback (projectiveMap k 1) C.base).flip (isAffineOpen_top _)
    rfl ne t le_top (hr.enters hi) ?_
  simp only [et,(hr i (hr.enters hi)).2]
  exact ker

theorem FamilyChart.equations_pivot (F : FamilyChart M C) (i : Q.A.Y ⟶ M.T)
    (eb : i ≫ₘ M.b = Q.π ≫ₘ s.g) (ep : Q.y ≫ₘ i ≫ₘ M.π = Q.z) :
    ∃ a b : Γ(C.W.toScheme,⊤), (a = 1 ∨ b = 1) ∧ atPoint C.u ⊤ le_top a = atPoint C.u ⊤ le_top b * C.oddRatio ^ 2 ∧
      (i.ker.comap F.j).ideal ⟨C.chartOpen 0,C.chart_affine 0⟩ = Ideal.span {C.formOn 0 1 a b} ∧
      (i.ker.comap F.j).ideal ⟨C.chartOpen 1,C.chart_affine 1⟩ = Ideal.span {C.formOn 1 0 b a} := by
  obtain ⟨a,b,piv,eq,k₁,k₂⟩ := C.form_pivot
  obtain ⟨t,et,ht,ke⟩ := F.upper_kernel i eb ep
  have ne : C.oddRatio ≠ 0 := div_ne_zero C.nj C.ni
  have e₁ := C.line_equation t et ht (by decide : (0 : Fin 2) ≠ 1) one_ne_zero
    (F := quadEq a b) (by rw [show (![1,C.oddRatio] : Fin 2 → L) 0 = 1 from rfl,div_one]; exact k₁)
  have e₂ := C.line_equation t et ht (by decide : (1 : Fin 2) ≠ 0) ne (F := quadEq b a)
    (by rw [show (![1,C.oddRatio] : Fin 2 → L) 0 = 1 from rfl,one_div]; exact k₂)
  rw [ke]
  simp only [quadEq,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C] at e₁ e₂
  exact ⟨a,b,piv,eq,e₁,e₂⟩

theorem FamilyChart.equations (F : FamilyChart M C) (i : Q.A.Y ⟶ M.T)
    (eb : i ≫ₘ M.b = Q.π ≫ₘ s.g) (ep : Q.y ≫ₘ i ≫ₘ M.π = Q.z) :
    ∃ a b : Γ(C.W.toScheme,⊤), atPoint C.u ⊤ le_top a = atPoint C.u ⊤ le_top b * C.oddRatio ^ 2 ∧
      (i.ker.comap F.j).ideal ⟨C.chartOpen 0,C.chart_affine 0⟩ = Ideal.span {C.formOn 0 1 a b} ∧
      (i.ker.comap F.j).ideal ⟨C.chartOpen 1,C.chart_affine 1⟩ = Ideal.span {C.formOn 1 0 b a} := by
  obtain ⟨a,b,_,h⟩ := F.equations_pivot i eb ep
  exact ⟨a,b,h⟩

#print axioms defines_map
#print axioms Sector.form_pivot
#print axioms FamilyChart.equations_pivot
#print axioms Sector.form
#print axioms Sector.line_equation
#print axioms FamilyChart.equations
end H4.LM.Corrected.Pencil.Diagonal
end
