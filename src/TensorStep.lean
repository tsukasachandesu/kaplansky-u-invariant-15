import ComplexData

/-!
# The coefficient space U tensor W inside the scalar extension L tensor W

The left tensor factor records the polynomial degree. The right
factor is fixed and carries the Clifford representation.
-/

namespace Kap15.Hilbert
open Module
open scoped TensorProduct Pointwise
variable {F L W : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup W] [Module F W]

def layer (W : Type) [AddCommGroup W] [Module F W] (U : Submodule F L) :
    Submodule F (L ⊗[F] W) :=
  LinearMap.range (U.subtype.rTensor W)

theorem layer_tmul {U : Submodule F L} {x : L} (hx : x ∈ U) (w : W) :
    x ⊗ₜ[F] w ∈ layer W U :=
  ⟨(⟨x,hx⟩ : U) ⊗ₜ[F] w,rfl⟩

theorem layer_induction {U : Submodule F L} {P : L ⊗[F] W → Prop}
    {v : L ⊗[F] W} (hv : v ∈ layer W U) (zero : P 0)
    (tmul : ∀ x ∈ U, ∀ w, P (x ⊗ₜ[F] w)) (add : ∀ x y, P x → P y → P (x+y)) : P v := by
  obtain ⟨t,rfl⟩ := hv
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul x w => exact tmul x x.property w
  | add x y hx hy => rw [map_add];exact add _ _ hx hy

theorem layer_fg (W : Type) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (U : Submodule F L) (hu : U.FG) : (layer W U).FG := by
  have := Module.Finite.iff_fg.mpr hu
  exact Module.Finite.iff_fg.mp (Module.Finite.range _)

theorem layer_dim (W : Type) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (U : Submodule F L) (hu : U.FG) :
    finrank F (layer W U) = finrank F W * finrank F U := by
  have := Module.Finite.iff_fg.mpr hu
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap
    (M := W) U.subtype (Submodule.subtype_injective U)
  unfold layer
  rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_tensorProduct,mul_comm]

theorem layer_action (W : Type) [AddCommGroup W] [Module F W] (V U : Submodule F L) :
    layer W (V*U) = V • layer W U := by
  apply le_antisymm
  · intro v hv
    refine layer_induction hv (Submodule.zero_mem _) ?_ (fun _ _ => Submodule.add_mem _)
    intro x hx w
    refine Submodule.mul_induction_on (C := fun x => x ⊗ₜ[F] w ∈ V • layer W U) hx ?_ ?_
    · intro r hr u hu
      have hs := Submodule.smul_mem_smul hr (layer_tmul hu w)
      rw [TensorProduct.smul_tmul',smul_eq_mul] at hs
      exact hs
    · intro x y hx hy
      rw [TensorProduct.add_tmul];exact Submodule.add_mem _ hx hy
  · apply Submodule.smul_le.mpr
    intro r hr v hv
    refine layer_induction (P := fun v => r • v ∈ layer W (V*U)) hv ?_ ?_ ?_
    · rw [smul_zero];exact Submodule.zero_mem _
    · intro x hx w
      rw [TensorProduct.smul_tmul',smul_eq_mul]
      exact layer_tmul (Submodule.mul_mem_mul hr hx) w
    · intro x y hx hy
      rw [smul_add];exact Submodule.add_mem _ hx hy

theorem layer_baseChange {U : Submodule F L} {v : L ⊗[F] W} (hv : v ∈ layer W U)
    (g : End F W) : g.baseChange L v ∈ layer W U := by
  refine layer_induction (P := fun v => g.baseChange L v ∈ layer W U) hv ?_ ?_ ?_
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x hx w
    rw [LinearMap.baseChange_tmul]
    exact layer_tmul hx _
  · intro x y hx hy
    rw [map_add];exact Submodule.add_mem _ hx hy

end Kap15.Hilbert
