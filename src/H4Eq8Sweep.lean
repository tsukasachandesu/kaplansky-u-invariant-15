import H4Eq8SquareModel

/-! # The independent-parameter image for the line bundle

The two field points are defined separately. The point of the trivial line
is generic by injectivity in one affine chart, not by a specialization map
from a rational function field.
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

variable {E : Type} [Field E] [Algebra L E]

theorem extend_value (x : Spec (.of L) ⟶ X) (y : Spec (.of E) ⟶ X)
    (e : y = Spec.map (CommRingCat.ofHom (algebraMap L E)) ≫ₘ x) {U : X.Opens}
    (h : ⊤ ≤ x ⁻¹ᵁ U) (g : ⊤ ≤ y ⁻¹ᵁ U) :
    atPoint y U g = (algebraMap L E).comp (atPoint x U h) := by
  subst y
  let f := CommRingCat.ofHom (algebraMap L E)
  ext r
  refine (atPoint_comp (Spec.map f) x h (show ⊤ ≤ Spec.map f ⁻¹ᵁ ⊤ from le_top) r).symm.trans ?_
  change (x.appLE _ _ h ≫ₘ (Spec.map f).appTop ≫ₘ (Scheme.ΓSpecIso _).hom).hom r =
    ((x.appLE _ _ h ≫ₘ (Scheme.ΓSpecIso _).hom) ≫ₘ f).hom r
  rw [Category.assoc,Scheme.ΓSpecIso_naturality]

theorem independent_over {R : Type} [CommRing R] (f : R →+* L) (hi : Function.Injective f)
    (z : E) (hz : Transcendental L z) : Equation.Defines ((algebraMap L E).comp f) z 0 := by
  unfold Equation.Defines
  rw [Ideal.span_singleton_eq_bot.mpr rfl,← RingHom.injective_iff_ker_eq_bot]
  intro a b h
  apply Polynomial.map_injective f hi
  apply transcendental_iff_injective.mp hz
  rw [Polynomial.aeval_def,Polynomial.aeval_def,Polynomial.eval₂_map,Polynomial.eval₂_map]
  exact h

theorem generic_line [IsIntegral S] [IsIntegral Y] {a : S ⟶ Spec (.of k)}
    {f : Y ⟶ S} {g : Y ⟶ projectiveSpace k 1} (h : IsPullback f g a (projectiveMap k 1))
    (x : Spec (.of L) ⟶ S) (hx : ∀ t, x t = genericPoint S)
    (y : Spec (.of E) ⟶ Y) (e : y ≫ₘ f = Spec.map (CommRingCat.ofHom (algebraMap L E)) ≫ₘ x)
    {i j : Fin 2} (ne : i ≠ j) (hg : ⊤ ≤ (y ≫ₘ g) ⁻¹ᵁ window k i)
    (tr : Transcendental L (atPoint (y ≫ₘ g) _ hg (ImageChart.ratio k i j))) :
    ∀ t, y t = genericPoint Y := by
  intro t
  obtain ⟨U,hu,hm,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint S ∈ (⊤ : S.Opens) from trivial)
  have hU : ⊤ ≤ x ⁻¹ᵁ U := fun s _ => by change x s ∈ U; rw [hx]; exact hm
  have hf : ⊤ ≤ (y ≫ₘ f) ⁻¹ᵁ U := by rw [e]; exact fun _ _ => hU (by trivial)
  let W := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ window k i
  have aw : IsAffineOpen W := ImageChart.affine h hu
    ((isAffineOpen_top _).image_of_isOpenImmersion (chart k i)) rfl
  have hw : ⊤ ≤ y ⁻¹ᵁ W := fun _ ht => ⟨hf ht,hg ht⟩
  have eq := independent_over _ (point_injective x hx hu hU) _ tr
  rw [← extend_value x _ e hU hf] at eq
  have ker := line_ideal h hu (V := W) rfl ne y hf hg eq
  dsimp only at ker
  rw [kernel_at y aw hw,Polynomial.eval₂_zero,Ideal.span_singleton_eq_bot.mpr rfl] at ker
  have inj := (RingHom.injective_iff_ker_eq_bot _).mpr ker
  rw [Subsingleton.elim t (genericPoint _)]
  apply ((tfae_isDominant_of_isIntegral y).out 2 1).mp
  refine ⟨⟨⊤,isAffineOpen_top _⟩,⟨W,aw⟩,⟨⟨t,trivial⟩⟩,⟨⟨y t,hw (show t ∈ (⊤ : (Spec (.of E)).Opens) from trivial)⟩⟩,hw,?_⟩
  exact Function.Injective.of_comp inj

section
variable {ι : Type} {a b : ι} {v : ι → L} {w : ι → ℤ}

def sweep (v : ι → L) (w : ι → ℤ) (l : ι) : RatFunc L :=
  if w l % 2 = 0 then algebraMap L (RatFunc L) (v l)
  else RatFunc.X * algebraMap L (RatFunc L) (v l)

theorem sweep_ne (h : v a ≠ 0) : sweep v w a ≠ 0 := by
  unfold sweep
  split
  · exact (map_ne_zero _).mpr h
  · exact mul_ne_zero RatFunc.X_ne_zero ((map_ne_zero _).mpr h)

theorem sweep_ratio (ha : w a % 2 = 0) (hb : w b % 2 = 1) :
    sweep v w b / sweep v w a = RatFunc.X * algebraMap L (RatFunc L) (v b / v a) := by
  simp [sweep,ha,hb,map_div₀,mul_div_assoc]

theorem sweep_trans (ha : v a ≠ 0) (hb : v b ≠ 0) (ea : w a % 2 = 0) (eb : w b % 2 = 1) :
    Transcendental L (sweep v w b / sweep v w a) := by
  rw [sweep_ratio ea eb]
  intro h
  have c := h.mul (isAlgebraic_algebraMap (A := RatFunc L) (v b / v a)).inv
  rw [mul_assoc,mul_inv_cancel₀ ((map_ne_zero (algebraMap L (RatFunc L))).mpr (div_ne_zero hb ha)),
    mul_one] at c
  exact RatFunc.transcendental_X c

theorem sweep_compare (ha : w a % 2 = 0) (hb : w b % 2 = 1) :
    let z := sweep v w b / sweep v w a
    let c := algebraMap L (RatFunc L) ((v b / v a)^2)
    z^2 - c = (1 - RatFunc.X^2) * (-c) := by
  simp only [sweep_ratio ha hb,map_pow]
  ring

end

theorem sweep_image {p : P ⟶ Spec (.of k)} (B : Source p) (x : Spec (.of L) ⟶ B.Y)
    {v : Fin (n+1) → L} {w : Fin (n+1) → ℤ} (mix : Mixed v w) :
    let y := Spec.map (CommRingCat.ofHom (algebraMap L (RatFunc L))) ≫ₘ x
    ∃ (T : Scheme.{0}) (π : T ⟶ B.Y) (g : T ⟶ projectiveSpace k n)
      (e : π ≫ₘ B.f ≫ₘ p = g ≫ₘ projectiveMap k n) (z : Spec (.of (RatFunc L)) ⟶ T)
      (_ : IsIntegral T), IsClosedImmersion (pullback.lift π g e) ∧ IsProper π ∧
      QuasiProjective (π ≫ₘ B.f ≫ₘ p) ∧ z ≫ₘ π = y ∧ (∀ u, z u = genericPoint T) ∧
      Reads (sweep v w) (z ≫ₘ g) := by
  intro y
  obtain ⟨i,_,hi,_⟩ := mix
  obtain ⟨T,π,g,e,z,it,hc,ez,gz,hr⟩ := row_closure (B.f ≫ₘ p) y (sweep v w) i (sweep_ne hi)
  obtain ⟨pr,qp⟩ := closed_properties B π g e hc
  exact ⟨T,π,g,e,z,it,hc,pr,qp,ez,gz,hr⟩

/-- Generic field point of a trivialized line bundle. The first coordinate
is one and the second is the independent variable times a nonzero ratio. -/
theorem line_test [IsIntegral S] [IsIntegral Y] {a : S ⟶ Spec (.of k)}
    {f : Y ⟶ S} {g : Y ⟶ projectiveSpace k 1} (h : IsPullback f g a (projectiveMap k 1))
    (x : Spec (.of L) ⟶ S) (hx : ∀ t, x t = genericPoint S)
    {v : Fin (n+1) → L} {w : Fin (n+1) → ℤ} {i j : Fin (n+1)}
    (hi : v i ≠ 0) (hj : v j ≠ 0) (ei : w i % 2 = 0) (ej : w j % 2 = 1) :
    let y := Spec.map (CommRingCat.ofHom (algebraMap L (RatFunc L))) ≫ₘ x
    let u : Fin 2 → RatFunc L := ![1,sweep v w j / sweep v w i]
    ∃ z : Spec (.of (RatFunc L)) ⟶ Y, z ≫ₘ f = y ∧ (∀ t, z t = genericPoint Y) ∧
      Reads u (z ≫ₘ g) := by
  intro y u
  obtain ⟨r,er,hr,vh⟩ := row_point (i := (0 : Fin 2)) (y ≫ₘ a) u rfl
  let z := h.lift y r er.symm
  have ef : z ≫ₘ f = y := h.lift_fst ..
  have eg : z ≫ₘ g = r := h.lift_snd ..
  refine ⟨z,ef,?_,by rw [eg]; exact reads_of_pivot r _ hr vh⟩
  have hg : ⊤ ≤ (z ≫ₘ g) ⁻¹ᵁ window k (0 : Fin 2) := by rw [eg]; exact hr
  refine generic_line h x hx z ef (show (0 : Fin 2) ≠ 1 by decide) hg ?_
  simp only [eg]
  exact (vh 1).symm ▸ sweep_trans hi hj ei ej

#print axioms extend_value
#print axioms independent_over
#print axioms generic_line
#print axioms sweep_ne
#print axioms sweep_ratio
#print axioms sweep_trans
#print axioms sweep_compare
#print axioms sweep_image
#print axioms line_test
end H4.LM.Corrected.Pencil.Diagonal
end
