import H4Eq8Dilation
import H4Eq8AmbientRow

/-! # The constructed dilation acts with weights zero and one on every chart -/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.LM H4.LM.Segre H4.Stacks433 H4.Stacks433.Homogeneous
namespace H4.LM.Corrected.Pencil.Diagonal
open Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] MvPolynomial.gradedAlgebra
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] [CharZero k] {T : Scheme.{0}}

theorem twice_chart (q : T ⟶ Spec (.of k)) {i : Fin 2} (a : T ⟶ Spec (.of (RingAt k i))) :
    Homogeneous.Same (twiceAt 1 (std (a ≫ₘ chart k i)))
      (std (shifted 2 lineWeight q a ≫ₘ chart k i)) := by
  refine Homogeneous.Same.trans ?_ (chart_row _).symm
  intro x
  obtain ⟨v,hv⟩ := chart_row a x
  let g := (T.presheaf.germ ⊤ x trivial).hom
  let r := Segre.read q
  have unit : IsUnit (g (r (2 ^ lineWeight i))) :=
    ((isUnit_iff_ne_zero.mpr (zpow_ne_zero _ two_ne_zero)).map r).map g
  refine ⟨v * unit.unit, fun j => ?_⟩
  have e : twiceAt 1 (std (a ≫ₘ chart k i)) j x = g (r (2 ^ lineWeight j)) * std (a ≫ₘ chart k i) j x := by
    by_cases hj : j = 1 <;> simp [twiceAt,lineWeight,hj,map_ofNat]
  rw [e,hv,Units.val_mul,IsUnit.unit_spec]
  change _ * (v.val * g (coord a j)) = _ * g (coord (shifted 2 lineWeight q a) j)
  rw [shifted_coord, map_mul]
  have mul : g (r (2 ^ lineWeight i)) * g (r (2 ^ (lineWeight j - lineWeight i))) =
      g (r (2 ^ lineWeight j)) := by
    rw [← map_mul, ← map_mul, ← zpow_add₀ two_ne_zero, add_sub_cancel]
  rw [← mul]
  ring

theorem dilation_acts {τ : projectiveSpace k 1 ⟶ projectiveSpace k 1}
    (hk : τ ≫ₘ projectiveMap k 1 = projectiveMap k 1)
    (h : Homogeneous.Same (twiceAt 1 (std (𝟙 (projectiveSpace k 1)))) (std τ)) :
    Acts 2 lineWeight (projectiveMap k 1) τ (𝟙 _) := by
  intro S f i a ha
  rw [Category.comp_id] at ha
  rw [Category.comp_id]
  apply Homogeneous.hom_ext
  · rw [Category.assoc, hk, Category.assoc, shifted_base]
  have r := h.base f
  have e : Homogeneous.read f (twiceAt 1 (std (𝟙 _))) = twiceAt 1 (Homogeneous.read f (std (𝟙 _))) := by
    funext j x
    by_cases he : j = 1 <;> simp [Homogeneous.read, twiceAt, he, map_ofNat]
  rw [e, std_read, std_read, Category.comp_id] at r
  refine r.symm.trans ?_
  rw [ha]
  exact twice_chart _ _

#print axioms twice_chart
#print axioms dilation_acts
end H4.LM.Corrected.Pencil.Diagonal
end
