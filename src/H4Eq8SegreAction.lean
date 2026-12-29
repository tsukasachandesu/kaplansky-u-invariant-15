import H4Eq8DiagonalChart

/-! # Combining two diagonal rows by the actual Segre immersion -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM H4.LM.Segre H4.LM.ProjectiveBaseChange
namespace H4.LM.Corrected.Pencil.Diagonal
open H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
attribute [local instance] MvPolynomial.gradedAlgebra
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X T : Scheme.{0}} {m n d : ℕ}
    (e : Idx m × Idx n ≃ Idx d) {i : Idx m} {j : Idx n}
    {u : k} (w : Idx m → ℤ) (v : Idx n → ℤ)

def sumWeights (l : Idx d) : ℤ := w (e.symm l).1 + v (e.symm l).2

theorem matrix_at (z : T ⟶ pair k m n) (r : T ⟶ Spec (.of k))
    (hr : z ≫ₘ left k m n ≫ₘ base k m = r)
    (a : T ⟶ Spec (.of (RingAt k i))) (b : T ⟶ Spec (.of (RingAt k j)))
    (ha : z ≫ₘ left k m n = a ≫ₘ chart k i) (hb : z ≫ₘ right k m n = b ≫ₘ chart k j) :
    z ≫ₘ morphism k m n e = matrix e r a b ≫ₘ chart k (e (i,j)) := by
  let U := square k (i,j)
  let f := IsOpenImmersion.lift U.ι z (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    constructor
    · change left k m n (z x) ∈ Set.range (chart k i)
      rw [← Scheme.Hom.comp_apply, ha]; exact ⟨a x,rfl⟩
    · change right k m n (z x) ∈ Set.range (chart k j)
      rw [← Scheme.Hom.comp_apply, hb]; exact ⟨b x,rfl⟩)
  have hf : f ≫ₘ inc k (i,j) = z := IsOpenImmersion.lift_fac ..
  have hl : f ≫ₘ row k (i,j) = a := by
    apply (cancel_mono (chart k i)).mp
    rw [Category.assoc, row_eq, ← Category.assoc, hf, ha]
  have hc : f ≫ₘ col k (i,j) = b := by
    apply (cancel_mono (chart k j)).mp
    rw [Category.assoc, col_eq, ← Category.assoc, hf, hb]
  rw [← hf, Category.assoc, inc_morphism, localMap, ← Category.assoc]
  congr 1
  apply chart_ext
  · rw [Category.assoc, matrix_base, matrix_base, structureMap, ← Category.assoc, hf, hr]
  intro t
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective t
  rw [entry, hl, hc]
  simp [matrix]

theorem shifted_matrix (hu : u ≠ 0) (r : T ⟶ Spec (.of k))
    (a : T ⟶ Spec (.of (RingAt k i))) (b : T ⟶ Spec (.of (RingAt k j))) :
    matrix e r (shifted u w r a) (shifted u v r b) =
      shifted u (sumWeights e w v) r (matrix e r a b) := by
  apply chart_ext
  · rw [matrix_base, shifted_base]
  intro l
  rw [shifted_coord]
  simp only [matrix, coord_make, shifted_coord, sumWeights, Equiv.symm_apply_apply]
  rw [show w (e.symm l).1 + v (e.symm l).2 - (w i + v j) =
    (w (e.symm l).1 - w i) + (v (e.symm l).2 - v j) by abel, zpow_add₀ hu, map_mul]
  ring

theorem acts_segre [IsIntegral X] (hu : u ≠ 0) (q : X ⟶ Spec (.of k))
    (σ : X ⟶ X) (hs : σ ≫ₘ q = q) (z : X ⟶ pair k m n)
    (hz : z ≫ₘ left k m n ≫ₘ base k m = q)
    (ha : Acts u w q σ (z ≫ₘ left k m n)) (hb : Acts u v q σ (z ≫ₘ right k m n)) :
    Acts u (sumWeights e w v) q σ (z ≫ₘ morphism k m n e) := by
  refine acts_of_generic _ _ hu q σ hs _ ?_ ?_
  · rw [Category.assoc, overBase, hz]
  intro K _ x _
  obtain ⟨i,a,ha'⟩ := point_chart (x ≫ₘ z ≫ₘ left k m n)
  obtain ⟨j,b,hb'⟩ := point_chart (x ≫ₘ z ≫ₘ right k m n)
  let r := x ≫ₘ q
  refine ⟨e (i,j),matrix e r a b,?_,?_⟩
  · rw [← Category.assoc]
    exact matrix_at e _ _ (by rw [Category.assoc, hz]) a b (by rw [Category.assoc, ha'])
      (by rw [Category.assoc, hb'])
  · rw [← Category.assoc σ, ← Category.assoc, ← shifted_matrix e w v hu]
    exact matrix_at e _ _ (by rw [Category.assoc, Category.assoc, hz, hs]) _ _
      (by rw [Category.assoc, Category.assoc]; exact ha x a ha')
      (by rw [Category.assoc, Category.assoc]; exact hb x b hb')

#print axioms matrix_at
#print axioms shifted_matrix
#print axioms acts_segre
end H4.LM.Corrected.Pencil.Diagonal
end
