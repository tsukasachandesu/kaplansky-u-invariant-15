import TensorSections
import SectionLead

/-! Coordinate descriptions of a finite-dimensional family and its scalar extensions. -/
noncomputable section
namespace Kap15.Hilbert
open Module Submodule Kap15.Hilbert.Graded
open scoped Pointwise TensorProduct

variable {F K T R : Type} [Field F] [Field K] [Field T] [Field R]
    [Algebra F K] [Algebra K T] [Algebra F T] [IsScalarTower F K T]
    [Algebra K R]

theorem section_coordinates (K : Type) [Field K] [Algebra F K] [Algebra K T]
    [IsScalarTower F K T] {A : Submodule F T} (ha : A.FG) :
    ∃ (r : ℕ) (j : (Fin r → K) →ₗ[K] T) (B : Submodule F (Fin r → K)),
      B.FG ∧ span K (B : Set (Fin r → K)) = ⊤ ∧ Function.Injective j ∧
      B.map (j.restrictScalars F) = A ∧ dim (extend K A) = (r:ℤ) := by
  let Z := extend K A
  have hZ : Z.FG := ha.span
  haveI : Module.Finite K Z := Module.Finite.iff_fg.mpr hZ
  let r := finrank K Z
  let e : (Fin r → K) ≃ₗ[K] Z := (Module.finBasis K Z).equivFun.symm
  let j := Z.subtype.comp e.toLinearMap
  have hi : Function.Injective j := Z.subtype_injective.comp e.injective
  have he : LinearMap.range j = Z := by
    rw [show j = Z.subtype.comp e.toLinearMap from rfl,LinearMap.range_comp,
      LinearEquiv.range,Submodule.map_top,range_subtype]
  let B := A.comap (j.restrictScalars F)
  have hb : B.map (j.restrictScalars F) = A := by
    apply map_comap_eq_of_le
    intro x hx
    have h : x ∈ LinearMap.range j := he.symm ▸ (show x ∈ Z from subset_span hx)
    exact h
  refine ⟨r,j,B,?_,?_,hi,hb,rfl⟩
  · apply Submodule.fg_of_fg_map_injective (f := j.restrictScalars F) hi
    rwa [hb]
  · apply Submodule.map_injective_of_injective hi
    rw [Submodule.map_span,Submodule.map_top,he]
    change span K ((B.map (j.restrictScalars F)) : Set T) = _
    rw [hb]
    rfl

theorem coordinate_extension {r : ℕ} (j : (Fin r → K) →ₗ[K] T)
    (hj : Function.Injective j) (R : Type) [Field R] [Algebra K R] :
    ∃ g : (Fin r → R) →ₗ[R] R ⊗[K] T, Function.Injective g ∧
      ∀ v : Fin r → K, g (fun i => algebraMap K R (v i)) = (1:R) ⊗ₜ[K] (j v) := by
  let e := (TensorProduct.piScalarRight K R R (Fin r)).symm
  have hi : Function.Injective (j.baseChange R) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := R) j hj
  refine ⟨(j.baseChange R).comp e.toLinearMap,hi.comp e.injective,fun v => ?_⟩
  change j.baseChange R (e (algebraMap (Fin r → K) (Fin r → R) v)) = _
  rw [TensorProduct.piScalarRight_symm_algebraMap]
  rfl

variable {M N : Type} [AddCommGroup M] [Module F M] [Module K M] [IsScalarTower F K M]
    [AddCommGroup N] [Module F N] [Module K N] [IsScalarTower F K N]

theorem linear_map_action (f : M →ₗ[K] N) (B : Submodule F M) (V : Submodule F K) :
    (V • B).map (f.restrictScalars F) = V • (B.map (f.restrictScalars F)) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    refine Submodule.smul_le.mpr ?_
    intro x hx y hy
    change f (x • y) ∈ V • (B.map (f.restrictScalars F))
    rw [map_smul]
    exact smul_mem_smul hx ⟨y,hy,rfl⟩
  · refine Submodule.smul_le.mpr ?_
    rintro x hx _ ⟨y,hy,rfl⟩
    exact ⟨x • y,smul_mem_smul hx hy,map_smul f x y⟩

theorem linear_action_dim (f : M →ₗ[K] N) (hf : Function.Injective f)
    (B : Submodule F M) (V : Submodule F K) :
    dim (V • B) = dim (V • (B.map (f.restrictScalars F))) := by
  rw [←linear_map_action]
  exact congrArg Int.ofNat
    (Submodule.equivMapOfInjective (f.restrictScalars F) hf (V • B)).finrank_eq

end Kap15.Hilbert
end
