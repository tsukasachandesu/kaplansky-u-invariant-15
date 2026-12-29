import H4DeformCenter
import H4Eq8Weights

/-! # Diagonal actions in normalized projective charts

The chart rule is natural in arbitrary test schemes, including nonreduced ones.
A check at field points over the generic point suffices on an integral ambient scheme.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open H4.LM H4.LM.Segre H4.LM.ProjectiveBaseChange H4.LM.ProjectiveIdeal
namespace H4.LM.Corrected.Pencil.Diagonal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
attribute [local instance] MvPolynomial.gradedAlgebra
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {S T X : Scheme.{0}} {m : ℕ} {i j : Fin (m+1)}
    (u : k) (w : Fin (m+1) → ℤ)

/-- Scale the ratios with respect to the same pivot. -/
def shifted (q : T ⟶ Spec (.of k)) (a : T ⟶ Spec (.of (RingAt k i))) :
    T ⟶ Spec (.of (RingAt k i)) :=
  make q (fun l => read q (u ^ (w l - w i)) * coord a l) (by simp)

theorem shifted_base (q : T ⟶ Spec (.of k)) (a : T ⟶ Spec (.of (RingAt k i))) :
    shifted u w q a ≫ₘ chart k i ≫ₘ projectiveMap k m = q := by
  exact make_base ..

theorem shifted_coord (q : T ⟶ Spec (.of k)) (a : T ⟶ Spec (.of (RingAt k i))) (l : Fin (m+1)) :
    coord (shifted u w q a) l = read q (u ^ (w l - w i)) * coord a l := by
  exact coord_make ..

theorem shifted_comp (r : S ⟶ T) (q : T ⟶ Spec (.of k)) (a : T ⟶ Spec (.of (RingAt k i))) :
    r ≫ₘ shifted u w q a = shifted u w (r ≫ₘ q) (r ≫ₘ a) := by
  apply chart_ext
  · rw [Category.assoc, shifted_base, shifted_base]
  intro l
  rw [coord_comp, shifted_coord, shifted_coord, read_comp, coord_comp, map_mul]

theorem shifted_eq (hu : u ≠ 0) (q : T ⟶ Spec (.of k))
    (a : T ⟶ Spec (.of (RingAt k i))) (b : T ⟶ Spec (.of (RingAt k j)))
    (e : a ≫ₘ chart k i = b ≫ₘ chart k j) :
    shifted u w q a ≫ₘ chart k i = shifted u w q b ≫ₘ chart k j := by
  apply chart_eq
  · rw [shifted_base, shifted_base]
  intro l
  rw [shifted_coord, shifted_coord, shifted_coord, transition a b e l,
    show w l - w i = w j - w i + (w l - w j) by omega, zpow_add₀ hu, map_mul]
  ring

/-- The projective row after `σ`, tested on every chart. -/
def Acts (q : X ⟶ Spec (.of k)) (σ : X ⟶ X) (v : X ⟶ projectiveSpace k m) : Prop :=
  ∀ {T : Scheme.{0}} (f : T ⟶ X) {i : Fin (m+1)} (a : T ⟶ Spec (.of (RingAt k i))),
    f ≫ₘ v = a ≫ₘ chart k i → f ≫ₘ σ ≫ₘ v = shifted u w (f ≫ₘ q) a ≫ₘ chart k i

/-- A single pivot per generic field point suffices. The equality then extends to the full
pivot open before precomposition by a possibly nonreduced test scheme. -/
theorem acts_of_generic [IsIntegral X] (hu : u ≠ 0) (q : X ⟶ Spec (.of k))
    (σ : X ⟶ X) (hs : σ ≫ₘ q = q) (v : X ⟶ projectiveSpace k m) (hv : v ≫ₘ projectiveMap k m = q)
    (h : ∀ {K : Type} [Field K] (x : Spec (.of K) ⟶ X), (∀ t, x t = genericPoint X) →
      ∃ (j : Fin (m+1)) (b : Spec (.of K) ⟶ Spec (.of (RingAt k j))),
        x ≫ₘ v = b ≫ₘ chart k j ∧ x ≫ₘ σ ≫ₘ v = shifted u w (x ≫ₘ q) b ≫ₘ chart k j) :
    Acts u w q σ v := by
  intro T f i a ha
  let U := v ⁻¹ᵁ (chart k i).opensRange
  let c := IsOpenImmersion.lift (chart k i) (U.ι ≫ₘ v) (by rintro _ ⟨x,rfl⟩; exact x.2)
  have hc : U.ι ≫ₘ v = c ≫ₘ chart k i := (IsOpenImmersion.lift_fac ..).symm
  have eq : U.ι ≫ₘ σ ≫ₘ v = shifted u w (U.ι ≫ₘ q) c ≫ₘ chart k i := by
    cases isEmpty_or_nonempty U.toScheme with
    | inl hE => exact isInitialOfIsEmpty.hom_ext _ _
    | inr hN =>
      have := isIntegral_of_isOpenImmersion U.ι
      let y := U.toScheme.fromSpecResidueField (genericPoint U.toScheme)
      have dom : IsDominant y := by
        constructor
        intro z
        apply closure_mono _ (specializes_iff_mem_closure.mp (genericPoint_specializes z))
        exact Set.singleton_subset_iff.mpr ⟨default, Scheme.fromSpecResidueField_apply ..⟩
      have := properProjectiveMap k m
      apply ext_of_isDominant_of_isSeparated (projectiveMap k m) _ y
      · obtain ⟨j,b,hb,he⟩ := h (y ≫ₘ U.ι) (by
          intro t
          exact (congrArg U.ι (show y t = genericPoint U.toScheme from
            Scheme.fromSpecResidueField_apply ..)).trans (genericPoint_eq_of_isOpenImmersion U.ι))
        rw [← Category.assoc, he, ← Category.assoc, shifted_comp, ← Category.assoc y U.ι]
        exact shifted_eq u w hu _ _ _ (by rw [← hb, Category.assoc, hc, Category.assoc])
      · simp only [Category.assoc, hv, hs, shifted_base]
  let r := IsOpenImmersion.lift U.ι f (by
    rintro _ ⟨x,rfl⟩
    rw [Scheme.Opens.range_ι]
    change v (f x) ∈ Set.range (chart k i)
    rw [← Scheme.Hom.comp_apply, ha]
    exact ⟨a x,rfl⟩)
  have hr : r ≫ₘ U.ι = f := IsOpenImmersion.lift_fac ..
  have ha' : r ≫ₘ c = a := by
    apply (cancel_mono (chart k i)).mp
    rw [Category.assoc, ← hc, ← Category.assoc, hr, ha]
  rw [← hr, Category.assoc, eq, ← Category.assoc, shifted_comp, ha', Category.assoc]

#print axioms shifted_base
#print axioms shifted_coord
#print axioms shifted_comp
#print axioms shifted_eq
#print axioms acts_of_generic
end H4.LM.Corrected.Pencil.Diagonal
end
