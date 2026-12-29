import H4Eq8Power
import Mathlib.AlgebraicGeometry.FunctionField

/-! # Nontrivial action at a periodic point over a fixed base and a scaled parameter -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {X S T : Scheme.{0}} [IsIntegral X] {x : X}

/-- A germ at the special value of the parameter is nonzero after pullback if
it is invertible at the image of the generic point. -/
theorem pull_nonzero (d : X ⟶ S) (a : S.presheaf.stalk (d x))
    (sp : d (genericPoint X) ⤳ d x) (hu : IsUnit (S.presheaf.stalkSpecializes sp a)) :
    d.stalkMap x a ≠ 0 := by
  intro h
  have e := d.stalkSpecializes_stalkMap_apply _ _ (genericPoint_specializes x) a
  rw [h, map_zero] at e
  exact (hu.map (d.stalkMap (genericPoint X)).hom).ne_zero e

/-- A periodic ambient point with principal maximal ideal over the special fibre.
No condition on the order of the automorphism or its action on a uniformizer. -/
theorem periodic_motion [IsNoetherianRing (X.presheaf.stalk x)] [CharZero (X.residueField x)]
    (σ : X ⟶ X) [IsIso σ] (g : X ⟶ T) (hg : σ ≫ g = g)
    (d : X ⟶ S) (τ : S ⟶ S) (hd : σ ≫ d = d ≫ τ)
    (drop : g x ≠ g (genericPoint X)) {e : X.presheaf.stalk x}
    (he : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = Ideal.span {e})
    (n : ℕ) (hn : 0 < n) (hx : σ^[n] x = x)
    {z : S} (hz : τ z = z) (h : d x = z) (a : S.presheaf.stalk z)
    (ha : ¬IsUnit a) (scale : fixedStalk hz a = 2 * a)
    (sp : d (genericPoint X) ⤳ z) (hu : IsUnit (S.presheaf.stalkSpecializes sp a)) :
    ∃ ρ : X.residueField x ⟶ X.residueField x, IsIso ρ ∧
      Spec.map ρ ≫ X.fromSpecResidueField x = X.fromSpecResidueField x ≫ homIter σ n ∧
      Spec.map ρ ≫ X.fromSpecResidueField x ≫ g = X.fromSpecResidueField x ≫ g ∧
      ∃ (m : ℕ) (y : X.residueField x), 0 < m ∧ y ≠ 0 ∧ ρ y = 2 ^ m * y ∧ ρ y ≠ y := by
  subst z
  obtain ⟨b, hb, hb'⟩ := base_nonunit g drop
  have fix : homIter σ n x = x := by rw [homIter_apply, hx]
  refine fixed_moving fix g (homIter_over g hg n) he b hb hb' (pull_nonzero d a sp hu)
    (fun u => ha (isUnit_of_map_unit (d.stalkMap x).hom _ u)) hn ?_
  have eq := fixed_parameter fix d (homIter_comp d hd n) (homIter_fixed hz n)
  change (d.stalkMap x ≫ fixedStalk fix) a = _
  rw [eq, CommRingCat.comp_apply, parameter_power hz a scale, map_mul, map_pow, map_ofNat]

#print axioms pull_nonzero
#print axioms periodic_motion

end H4.LM.Corrected.Pencil.Deformation
end
