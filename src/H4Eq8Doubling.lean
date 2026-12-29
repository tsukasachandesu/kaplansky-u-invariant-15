import H4Eq8EndpointIdeal
import H4Eq8CompareHere

/-! # The quadratic divisor has twice the value of the lower model

Compare both equations with the same rational function. On the reverse
chart the change of sign is absorbed in the generator from the base.
Three doublings in the fixed quotient kill every moving stage.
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

theorem ratio_nonzero : (1 - RatFunc.X ^ 2 : RatFunc L) ≠ 0 := by
  intro h
  apply (RatFunc.transcendental_X (K := L))
  rcases sq_eq_one_iff.mp (sub_eq_zero.mp h).symm with h|h
  · rw [h]; exact isAlgebraic_one
  · rw [h]; exact isAlgebraic_one.neg

theorem ratio_finite {A B D : L} (h : A = B * D^2) (X : L) :
    A - B * (X * D)^2 = (1 - X^2) * (A * (1 : L)^2) := by
  rw [h]; ring

theorem ratio_reverse {A B D : L} (h : A = B * D^2) (hd : D ≠ 0) {X : L} (hx : X ≠ 0) :
    B - A * (X * D)⁻¹ ^ 2 = (1 - X^2) * (-A * (X * D)⁻¹ ^ 2) := by
  rw [h]; field_simp; ring

variable {p : P ⟶ Spec (.of k)} {V D : Source p} [Algebra k L] {ρ : L →ₐ[k] L}
    {x : Spec (.of L) ⟶ V.Y}
variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P]
    {s : Stage V D ρ x} {d : ℤ} {Q : Square s d} {M : Swept Q} {C : Sector Q}

abbrev Sector.readCoeff (C : Sector Q) := (algebraMap L (RatFunc L)).comp (atPoint C.u ⊤ le_top)

theorem Sector.parameters (C : Sector Q) (t : Spec (.of (RatFunc L)) ⟶ C.line)
    (et : t ≫ₘ C.down = Spec.map (CommRingCat.ofHom (algebraMap L (RatFunc L))) ≫ₘ C.u)
    (ht : Reads ![1,sweep s.v s.w C.r.2.val / sweep s.v s.w C.r.1.val] (t ≫ₘ C.param)) :
    let Z := RatFunc.X * algebraMap L (RatFunc L) C.oddRatio
    ∃ (h₀ : ⊤ ≤ t ⁻¹ᵁ C.chartOpen 0) (h₁ : ⊤ ≤ t ⁻¹ᵁ C.chartOpen 1),
      (∀ a, atPoint t _ h₀ (C.coeffOn 0 a) = C.readCoeff a) ∧
      (∀ a, atPoint t _ h₁ (C.coeffOn 1 a) = C.readCoeff a) ∧
      atPoint t _ h₀ (C.variableOn 0 1) = Z ∧ atPoint t _ h₁ (C.variableOn 1 0) = Z⁻¹ := by
  intro Z
  rw [sweep_ratio C.r.1.property C.r.2.property] at ht
  have nz : Z ≠ 0 := mul_ne_zero RatFunc.X_ne_zero ((map_ne_zero _).mpr (div_ne_zero C.nj C.ni))
  have h₀ : ⊤ ≤ t ⁻¹ᵁ C.chartOpen 0 := fun _ h => ⟨trivial,ht.enters (i := 0) one_ne_zero h⟩
  have h₁ : ⊤ ≤ t ⁻¹ᵁ C.chartOpen 1 := fun _ h => ⟨trivial,ht.enters (i := 1) nz h⟩
  have he (i : Fin 2) (hi : ⊤ ≤ t ⁻¹ᵁ C.chartOpen i) (a) :
      atPoint t _ hi (C.coeffOn i a) = C.readCoeff a := by
    exact (atPoint_comp t C.down inf_le_left hi a).trans
      (DFunLike.congr_fun (extend_value C.u _ et le_top le_top) a)
  refine ⟨h₀,h₁,he 0 _,he 1 _,?_,?_⟩
  · unfold Sector.variableOn
    rw [atPoint_comp _ C.param inf_le_right,(ht _ _).2]
    exact div_one Z
  · unfold Sector.variableOn
    rw [atPoint_comp _ C.param inf_le_right,(ht _ _).2]
    exact one_div Z

theorem compare_at {I J K : X.IdealSheafData} (x : Spec (.of L) ⟶ X) {r : L} (nr : r ≠ 0)
    {z : X} {U : X.Opens} (hu : IsAffineOpen U) (hz : z ∈ U) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (f g a : Γ(X,U)) (ef : I.ideal ⟨U,hu⟩ = Ideal.span {f})
    (eg : J.ideal ⟨U,hu⟩ = Ideal.span {g}) (ea : K.ideal ⟨U,hu⟩ = Ideal.span {a})
    (ng : atPoint x _ h g ≠ 0) (na : atPoint x _ h a ≠ 0)
    (e : atPoint x _ h f = r * (atPoint x _ h a * (atPoint x _ h g)^2)) :
    CompareHere I J K x r z := by
  have nf : atPoint x _ h f ≠ 0 := e.symm ▸ mul_ne_zero nr (mul_ne_zero na (pow_ne_zero 2 ng))
  exact ⟨⟨U,hu⟩,hz,h,f,g,a,ef,eg,ea,fun h => nf (by rw [h,map_zero]),
    fun h => ng (by rw [h,map_zero]),by rw [map_mul,map_pow,e]⟩

theorem FamilyChart.compare (F : FamilyChart M C) (i : Q.A.Y ⟶ M.T)
    (eb : i ≫ₘ M.b = Q.π ≫ₘ s.g) (ep : Q.y ≫ₘ i ≫ₘ M.π = Q.z)
    (σ τ : Q.B.Y ⟶ M.T) (eσ : σ ≫ₘ M.π = 𝟙 _) (eτ : τ ≫ₘ M.π = 𝟙 _)
    (hσ : Reads (endRow s 0) (Q.z ≫ₘ σ ≫ₘ M.b)) (hτ : Reads (endRow s 1) (Q.z ≫ₘ τ ≫ₘ M.b))
    (y : C.line) : CompareHere i.ker τ.ker ((i.ker.comap σ).comap M.π) M.z
      (1 - RatFunc.X ^ 2) (F.j y) := by
  obtain ⟨a,b,piv,eq,f,g⟩ := F.equations_pivot i eb ep
  obtain ⟨e₁,e₀⟩ := F.end_equation 1 0 (by decide) τ eτ hτ
  have k := F.zero_restrict σ eσ hσ _ a b f
  obtain ⟨t,et,_,ed,hr⟩ := F.parameter
  obtain ⟨h₀,h₁,c₀,c₁,v₀,v₁⟩ := C.parameters t ed hr
  let D' := algebraMap L (RatFunc L) C.oddRatio
  have nd : D' ≠ 0 := (map_ne_zero _).mpr (div_ne_zero C.nj C.ni)
  have ea : C.readCoeff a = C.readCoeff b * D'^2 := by
    unfold Sector.readCoeff D'
    rw [RingHom.comp_apply,RingHom.comp_apply,eq,map_mul,map_pow]
  have na : C.readCoeff a ≠ 0 := by
    rcases piv with h|h
    · rw [h,map_one]; exact one_ne_zero
    · rw [ea,h,map_one,one_mul]; exact pow_ne_zero _ nd
  have := IsOpenImmersion.of_isPullback F.pb.flip (inferInstance : IsOpenImmersion C.W.ι)
  refine CompareHere.push F.j t M.z et ?_
  obtain ⟨l,hl⟩ := window_cover (C.param y)
  have hy : y ∈ C.chartOpen l := ⟨trivial,hl⟩
  rcases (show l = 0 ∨ l = 1 by fin_cases l <;> decide) with rfl|rfl
  · refine compare_at t ratio_nonzero (C.chart_affine 0) hy h₀ _ 1 _ f ?_ (k 0) ?_ ?_ ?_
    · rw [e₀,Ideal.span_singleton_one]
    · rw [map_one]; exact one_ne_zero
    · rw [c₀]; exact na
    · unfold Sector.formOn
      rw [map_sub,map_mul,map_pow,c₀,c₀,v₀,map_one]
      exact ratio_finite ea _
  · refine compare_at t ratio_nonzero (C.chart_affine 1) hy h₁ _ _ (-(C.coeffOn 1 a)) g e₁ ?_ ?_ ?_ ?_
    · rw [k 1,Ideal.span_singleton_neg]
    · rw [v₁]; exact inv_ne_zero (mul_ne_zero RatFunc.X_ne_zero nd)
    · rw [map_neg,c₁]; exact neg_ne_zero.mpr na
    · unfold Sector.formOn
      rw [map_sub,map_mul,map_pow,c₁,c₁,v₁,map_neg,c₁]
      exact ratio_reverse ea nd RatFunc.X_ne_zero

theorem Square.double (Q : Square s d) : bareValue d Q.A = (2 : ℤ) • bareValue d Q.B := by
  obtain ⟨M⟩ := Q.swept
  obtain ⟨i,ci,ei,eb,ep⟩ := M.upper
  obtain ⟨σ,eσ,hσ⟩ := M.endpoint 0
  obtain ⟨τ,eτ,hτ⟩ := M.endpoint 1
  have := M.proper
  have : IsClosedImmersion (τ ≫ₘ M.π) := by rw [eτ]; infer_instance
  have := IsClosedImmersion.of_comp τ M.π
  refine compare_value (A := Q.A) (B := Q.B) (V := M.total) d M.π rfl (axis M.b) M.charts
    i ei σ τ eτ M.z M.generic (1 - RatFunc.X ^ 2) ?_
  intro z
  obtain ⟨C,hc⟩ := Q.sector (M.π z)
  obtain ⟨j,hj,he⟩ := M.expand_chart C
  let F : FamilyChart M C := ⟨j,hj,he⟩
  have mem : z ∈ Set.range (pullback.fst M.π C.W.ι) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨⟨_,hc⟩,rfl⟩
  obtain ⟨y,hy⟩ := mem
  have w : F.j (hj.isoPullback.inv y) = z := by
    change j (hj.isoPullback.inv y) = z
    rw [← Scheme.Hom.comp_apply,hj.isoPullback_inv_fst,hy]
  rw [← w]
  exact F.compare i eb ep σ τ eσ eτ hσ hτ _

theorem Stage.vanish (s : Stage V D ρ x) (d : ℤ) : bareValue d D = 0 := by
  let S : Set (Residue p d) := {a | ∃ W : Source p, Nonempty (Stage V W ρ x) ∧ bareValue d W = a}
  refine doubled_zero d S ?_ _ ⟨D,⟨s⟩,rfl⟩
  rintro _ ⟨W,⟨t⟩,rfl⟩
  obtain ⟨Q⟩ := t.square d
  exact ⟨bareValue d Q.B,⟨Q.B,Q.again,rfl⟩,Q.val.symm.trans Q.double⟩

#print axioms ratio_nonzero
#print axioms Sector.parameters
#print axioms FamilyChart.compare
#print axioms Square.double
#print axioms Stage.vanish
end H4.LM.Corrected.Pencil.Diagonal
end
