import H4Eq8FixedPoint
import H4Eq8Orbit

/-! # Passing from one scaling to a power fixing an exceptional point -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {X T : Scheme.{0}} {σ : X ⟶ X} {x : X}

/-- Iteration in the category of schemes, in the order of `Function.iterate`. -/
def homIter (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => f ≫ homIter f n

instance [IsIso σ] (n : ℕ) : IsIso (homIter σ n) := by
  induction n <;> rw [homIter] <;> infer_instance

theorem homIter_apply (n : ℕ) : homIter σ n x = σ^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (x := σ x)

theorem homIter_over (g : X ⟶ T) (hg : σ ≫ g = g) (n : ℕ) : homIter σ n ≫ g = g := by
  induction n with
  | zero => exact Category.id_comp _
  | succ n ih => rw [homIter, Category.assoc, ih, hg]

theorem homIter_comp (g : X ⟶ T) {τ : T ⟶ T} (hg : σ ≫ g = g ≫ τ) (n : ℕ) :
    homIter σ n ≫ g = g ≫ homIter τ n := by
  induction n with
  | zero => simp [homIter]
  | succ n ih => rw [homIter, homIter, Category.assoc, ih, ← Category.assoc, hg, Category.assoc]

theorem homIter_fixed (hx : σ x = x) (n : ℕ) : homIter σ n x = x := by
  rw [homIter_apply, Function.iterate_fixed hx]

theorem fixedStalk_comp {τ : X ⟶ X} (h : σ x = x) (h' : τ x = x) :
    fixedStalk (show (σ ≫ τ) x = x from (congrArg τ h).trans h') = fixedStalk h' ≫ fixedStalk h := by
  unfold fixedStalk
  rw [Scheme.Hom.stalkMap_comp, Category.assoc, τ.stalkMap_congr_point_assoc x (σ x) h.symm]
  dsimp only [TopCat.Presheaf.stalkCongr]
  erw [TopCat.Presheaf.stalkSpecializes_comp_assoc]
  rfl

/-- A weight-one parameter acquires weight `n` under the power stabilizing a component. -/
theorem parameter_power (hx : σ x = x) (a : X.presheaf.stalk x) (ha : fixedStalk hx a = 2 * a)
    (n : ℕ) : fixedStalk (homIter_fixed hx n) a = 2 ^ n * a := by
  induction n with
  | zero => simp [homIter, fixedStalk, TopCat.Presheaf.stalkCongr]
  | succ n ih =>
    have h := fixedStalk_comp hx (homIter_fixed hx n)
    change fixedStalk (σ := σ ≫ homIter σ n) (x := x) (homIter_fixed hx (n+1)) a = _
    rw [h]
    change fixedStalk hx (fixedStalk (homIter_fixed hx n) a) = _
    rw [ih, map_mul, map_pow, map_ofNat, ha, pow_succ, mul_assoc]

/-- A strict specialization of the base image supplies a nonzero nonunit on the source.
This does not require dominance or a chosen affine chart on the base. -/
theorem base_nonunit [IsIntegral X] (g : X ⟶ T) (h : g x ≠ g (genericPoint X)) :
    ∃ a : T.presheaf.stalk (g x), g.stalkMap x a ≠ 0 ∧ ¬IsUnit (g.stalkMap x a) := by
  have sp := (genericPoint_specializes x).map g.continuous
  have bad : ¬g x ⤳ g (genericPoint X) := fun e => h (e.antisymm sp).eq
  rw [specializes_iff_forall_open] at bad
  push Not at bad
  obtain ⟨V, hv, hy, hx⟩ := bad
  obtain ⟨U, hU, hu, -⟩ := exists_isAffineOpen_mem_and_subset (show g x ∈ (⊤ : T.Opens) from trivial)
  obtain ⟨r, le, hr⟩ := hU.exists_basicOpen_le (⟨_, hy⟩ : (⟨V,hv⟩ : T.Opens)) (sp.mem_open U.isOpen hu)
  refine ⟨T.presheaf.germ U (g x) hu r, ?_⟩
  rw [g.germ_stalkMap_apply]
  have same := g.preimage_basicOpen r
  constructor
  · have hη : genericPoint X ∈ X.basicOpen (g.app U r) := by rw [← same]; exact hr
    have unit := (X.mem_basicOpen _ _ (show genericPoint X ∈ g ⁻¹ᵁ U from sp.mem_open U.isOpen hu)).mp hη
    intro eq
    have z := congrArg (X.presheaf.stalkSpecializes (genericPoint_specializes x)) eq
    erw [TopCat.Presheaf.germ_stalkSpecializes_apply, map_zero] at z
    exact unit.ne_zero z
  · intro u
    have hm := (X.mem_basicOpen _ _ (show x ∈ g ⁻¹ᵁ U from hu)).mpr u
    rw [← same] at hm
    exact hx (le hm)

#print axioms homIter_apply
#print axioms homIter_over
#print axioms homIter_comp
#print axioms homIter_fixed
#print axioms fixedStalk_comp
#print axioms parameter_power
#print axioms base_nonunit

end H4.LM.Corrected.Pencil.Deformation
end
