import H4Eq8RatioIdeal
import H4ExcLine
import H4A3Split

/-! # A smooth pointed model of the algebraic adjunction divisor

Use the dual of the ideal line, not the ideal line, for the canonical
section. The output retains both local equations for the degree comparison.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits H4.LM H4.Stacks433
open H4.Generic.Cycles IntermediateField Hironaka Desingularization.Blowup
open H4.LM.LogModel H4.LM.Bertini H4.Stacks433.Exceptional
namespace H4.LM.Corrected.Pencil.Deformation
open ImageChart
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k K L : Type} [Field k] [Field K] [Field L] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}
    {X : Scheme.{0}} [IsIntegral X] {I : X.IdealSheafData}

theorem cartier_of_spans (hn : NonzeroOnComponents I)
    (h : ∀ x : X, ∃ (U : X.affineOpens) (r : Γ(X,U.1)), x ∈ U.1 ∧ I.ideal U = Ideal.span {r}) :
    IsLocallyGeneratedByNonZeroDivisor I := by
  intro x
  obtain ⟨U,r,hx,e⟩ := h x
  have : Nonempty U.1 := ⟨⟨x,hx⟩⟩
  refine ⟨U,r,hx,mem_nonZeroDivisors_of_ne_zero ?_,e⟩
  intro hr
  apply stalkIdeal_ne_bot_of_nonzeroOnComponents I hn x
  rw [stalkIdeal_eq_map_germ I x U hx,e,hr,Ideal.span_singleton_zero,Ideal.map_bot]

theorem dual_section (G : Gens I) :
    ∃ u : ∀ z : X, LocalRing z, (A3.dual (idealLine G)).IsSection u ∧
      ∀ z, stalkIdeal I z = Ideal.span {u z} := by
  let u := fun z => X.presheaf.germ (G.V z).1 z (G.mem z) (G.e z)
  refine ⟨u,fun x => ?_,fun z => ?_⟩
  · refine germAt_of_constant _ x (G.V x).1 (G.mem x) (Exceptional.gen G x).val ?_
    intro z hz
    change atGeneric z (u z * ((((idealLine G).frame x z)⁻¹)⁻¹).val) = _
    rw [inv_inv,map_mul]
    have e := congrArg Units.val (line_frame G hz)
    rw [Units.val_div_eq_div_val] at e
    change atGeneric z ((idealLine G).frame x z).val = _ at e
    rw [e]
    change (Exceptional.gen G z).val * _ = _
    rw [mul_comm,div_mul_cancel₀ _ (Exceptional.gen G z).ne_zero]
  · rw [stalkIdeal_eq_map_germ I z (G.V z) (G.mem z),G.span,Ideal.map_span,Set.image_singleton]

theorem window_cover {n : ℕ} (x : projectiveSpace k n) :
    ∃ i : Fin (n+1), x ∈ window k i := by
  obtain ⟨i,z,hz⟩ := (ProjectiveBaseChange.chartOpenCover k n).exists_eq x
  refine ⟨i,?_⟩
  rw [window,Scheme.Hom.image_top_eq_opensRange]
  exact ⟨z,hz⟩

theorem row_cartier (A : Source p) {n : ℕ} (b : A.Y ⟶ projectiveSpace k n)
    (y : Spec (.of L) ⟶ total A) (hn : NonzeroOnComponents y.ker)
    (chart : ∀ (l : Fin (n+1)) (D : A.Y.Opens), IsAffineOpen D →
      ∀ e : D ≤ b ⁻¹ᵁ window k l, Nonempty D →
      let F := Equation.row fun t => (b.appLE _ D e).hom (ImageChart.ratio k l t)
      F.natDegree = n ∧ F.coeff 0 ≠ 0 ∧ PrincipalOn y (down A) (param A) D 0 1 F ∧
      PrincipalOn y (down A) (param A) D 1 0 (Polynomial.reflect n F)) :
    IsLocallyGeneratedByNonZeroDivisor y.ker := by
  apply cartier_of_spans hn
  intro z
  obtain ⟨l,hl⟩ := window_cover (b (down A z))
  obtain ⟨D,hd,hz,e⟩ := exists_isAffineOpen_mem_and_subset
    (show down A z ∈ b ⁻¹ᵁ window k l from hl)
  obtain ⟨_,_,⟨h₀,e₀⟩,⟨h₁,e₁⟩⟩ := chart l D hd e ⟨⟨_,hz⟩⟩
  obtain ⟨i,hi⟩ := window_cover (param A z)
  rcases (show i = 0 ∨ i = 1 by
      exact (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i) with rfl|rfl
  · exact ⟨⟨_,h₀⟩,_,⟨hz,hi⟩,e₀⟩
  · exact ⟨⟨_,h₁⟩,_,⟨hz,hi⟩,e₁⟩

variable [CharZero k] [IsIntegral P] [Smooth p] [QuasiCompact p] [CompactSpace P] [Algebra K L]

theorem algebraic_cut (T : Source p) (x : Spec (.of K) ⟶ T.Y) [SurjectiveOnStalks x] (d : ℤ)
    (hx : x (IsLocalRing.closedPoint K) = genericPoint T.Y)
    {c : L} (hc : _root_.IsIntegral K c) (hne : c ≠ 0) :
    let n := (minpoly K c).natDegree
    ∃ (A : Source p) (b : A.Y ⟶ projectiveSpace k n) (y : Spec (.of K⟮c⟯) ⟶ total A)
      (G : Gens y.ker) (W : Source p) (w : Spec (.of K⟮c⟯) ⟶ W.Y),
      SurjectiveOnStalks w ∧ (∀ t, w t = genericPoint W.Y) ∧
      w ≫ₘ W.f = Spec.map (CommRingCat.ofHom (algebraMap K K⟮c⟯)) ≫ₘ x ≫ₘ T.f ∧
      bareValue d A = bareValue d T ∧ b ≫ₘ projectiveMap k n = A.f ≫ₘ p ∧
      bareValue d W = lineValue d (ambient A) (A3.dual (idealLine G)) ∧
      ∀ (l : Fin (n+1)) (D : A.Y.Opens), IsAffineOpen D →
        ∀ e : D ≤ b ⁻¹ᵁ window k l, Nonempty D →
        let F := Equation.row fun t => (b.appLE _ D e).hom (ImageChart.ratio k l t)
        F.natDegree = n ∧ F.coeff 0 ≠ 0 ∧ PrincipalOn y (down A) (param A) D 0 1 F ∧
        PrincipalOn y (down A) (param A) D 1 0 (Polynomial.reflect n F) := by
  intro n
  obtain ⟨A,b,y,eq,eb,sy,iy,hn,hy,chart⟩ := algebraic_ideals T x d hx hc hne
  obtain ⟨G⟩ := exists_gens (row_cartier A b y hn chart)
  obtain ⟨u,hu,eu⟩ := dual_section G
  have : IsIntegral y.ker.subscheme := iy
  obtain ⟨W,w,sw,gw,ew,val⟩ := integral_value d (ambient A) hn _ hu eu y.toImage (image_point y _)
  refine ⟨A,b,y,G,W,w,sw,gw,?_,eq,eb,val,chart⟩
  rw [ew,← hy]
  exact y.toImage_imageι_assoc _

#print axioms cartier_of_spans
#print axioms dual_section
#print axioms window_cover
#print axioms row_cartier
#print axioms algebraic_cut
end H4.LM.Corrected.Pencil.Deformation
end
