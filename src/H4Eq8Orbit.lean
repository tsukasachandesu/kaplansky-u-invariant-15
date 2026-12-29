import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.NoetherianSpace

/-! # Periodicity at the generic point of a component of an invariant closed subscheme

Only the permutation of components has finite order. The ambient automorphism
can have infinite order and the closed subscheme need not be reduced.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace H4.LM.Corrected.Pencil.Deformation
set_option autoImplicit false
set_option relaxedAutoImplicit false

variable {A : Type} [TopologicalSpace A]

private theorem component_image (u : A ≃ₜ A) {S : Set A} (h : S ∈ irreducibleComponents A) :
    u '' S ∈ irreducibleComponents A := by
  refine ⟨h.1.image u u.continuous.continuousOn, fun T hT le y hy => ?_⟩
  have back := h.2 (hT.image u.symm u.symm.continuous.continuousOn)
    (fun z hz => ⟨u z, le ⟨z, hz, rfl⟩, u.symm_apply_apply z⟩)
  exact ⟨u.symm y, back ⟨y, hy, rfl⟩, u.apply_symm_apply y⟩

/-- On a noetherian T₀ space every generic point of a component is periodic. -/
theorem generic_periodic [T0Space A] [NoetherianSpace A] (u : A ≃ₜ A)
    (x : genericPoints A) : ∃ n : ℕ, 0 < n ∧ u^[n] x.val = x.val := by
  have : Finite (genericPoints A) := genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  let v : genericPoints A → genericPoints A := fun y => ⟨u y.val, by
    have mem := component_image u y.property
    rwa [u.image_closure, Set.image_singleton] at mem⟩
  have inj : Function.Injective v := fun _ _ e => Subtype.ext (u.injective (congrArg Subtype.val e))
  obtain ⟨n, hn, e⟩ := inj.mem_periodicPts x
  have semi : Function.Semiconj Subtype.val v u := fun _ => rfl
  exact ⟨n, hn, ((semi.iterate_right n) x).symm.trans (congrArg Subtype.val e)⟩

variable {X : Scheme.{0}} (I : X.IdealSheafData) (σ : X ⟶ X) [IsIso σ]

/-- Restriction of an automorphism to a scheme-theoretically invariant subscheme. -/
theorem invariant_subscheme (h : I.comap σ = I) :
    ∃ τ : I.subscheme ⟶ I.subscheme, IsIso τ ∧ τ ≫ I.subschemeι = I.subschemeι ≫ σ := by
  have ex : ∃ τ : (I.comap σ).subscheme ⟶ I.subscheme, IsIso τ ∧
      τ ≫ I.subschemeι = (I.comap σ).subschemeι ≫ σ := by
    refine ⟨(I.comapIso σ).hom ≫ pullback.snd _ _, inferInstance, ?_⟩
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, I.comapIso_hom_fst]
  rwa [h] at ex

/-- The generic point is expressed on the ambient scheme, where the local ring is taken. -/
theorem component_periodic [NoetherianSpace I.subscheme] (h : I.comap σ = I)
    {Y : Scheme.{0}} [IsIntegral Y] (j : Y ⟶ X) {S : Set I.subscheme}
    (hS : S ∈ irreducibleComponents I.subscheme) (hr : Set.range j = I.subschemeι '' S) :
    ∃ n : ℕ, 0 < n ∧ σ^[n] (j (genericPoint Y)) = j (genericPoint Y) := by
  obtain ⟨τ, hi, he⟩ := invariant_subscheme I σ h
  let x := genericPoints.ofComponent (α := I.subscheme) ⟨S, hS⟩
  have hx : IsGenericPoint x.val S := genericPoints.isGenericPoint_ofComponent ⟨S, hS⟩
  have hy := (genericPoint_spec Y).image j.continuous
  rw [Set.image_univ, hr] at hy
  have eq := hy.eq (hx.image I.subschemeι.continuous)
  obtain ⟨n, hn, e⟩ := generic_periodic τ.homeomorph x
  have semi : Function.Semiconj I.subschemeι τ.homeomorph σ := fun z =>
    congrArg (fun f : I.subscheme ⟶ X => f z) he
  rw [eq]
  exact ⟨n, hn, ((semi.iterate_right n) x.val).symm.trans (congrArg I.subschemeι e)⟩

#print axioms generic_periodic
#print axioms invariant_subscheme
#print axioms component_periodic

end H4.LM.Corrected.Pencil.Deformation
end
