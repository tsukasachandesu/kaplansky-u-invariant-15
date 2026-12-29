import GrowthParity

/-! Scalar extension of finite sections to a tensor product preserves
all dimensions, with no linear disjointness assumption on fields. -/
namespace Kap15.Hilbert
open Module Submodule
open scoped TensorProduct Pointwise

variable {F T : Type} [Field F] [Field T] [Algebra F T]
    (E : Type) [Field E] [Algebra F E]

theorem tensor_finrank (U : Submodule F T) :
    finrank E (U.baseChange E) = finrank F U := by
  have hin : Function.Injective (U.subtype.baseChange E) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := E) U.subtype (subtype_injective _)
  rw [Submodule.baseChange,LinearMap.finrank_range_of_inj hin,Module.finrank_baseChange]

theorem tensor_fg {U : Submodule F T} (hu : U.FG) : (U.baseChange E).FG := by
  obtain ⟨s,hs,rfl⟩ := fg_def.mp hu
  rw [Submodule.baseChange_span]
  exact fg_span (hs.image _)

theorem tensor_mul (U V : Submodule F T) :
    (U * V).baseChange E = U.baseChange E * V.baseChange E := by
  let j : T →ₐ[F] E ⊗[F] T := Algebra.TensorProduct.includeRight
  have he (A : Submodule F T) : A.baseChange E = span E (A.map j.toLinearMap : Set (E ⊗[F] T)) :=
    baseChange_eq_span _ _
  rw [he,he U,he V,Submodule.map_mul,Submodule.mul_def,span_span_of_tower,span_mul_span]

theorem tensor_pow (V : Submodule F T) (n : ℕ) :
    (V ^ n).baseChange E = (V.baseChange E)^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Submodule.one_eq_span,baseChange_span,Set.image_singleton,
      Submodule.one_eq_span]
    rfl
  | succ n ih => rw [pow_succ,pow_succ,tensor_mul,ih]

theorem tensor_section {m : ℕ} (x : Fin m → T) (U : Submodule F T) :
    let j : T →ₐ[F] E ⊗[F] T := Algebra.TensorProduct.includeRight
    (fun n : ℕ => (finrank E ↥((span E (Set.range (fun i => j (x i))))^n * U.baseChange E) : ℤ))
      = sectionDim (space F x) U := by
  intro j
  have he : (space F x).baseChange E = span E (Set.range (fun i => j (x i))) := by
    rw [space,baseChange_span,← Set.range_comp]
    rfl
  funext n
  rw [←he,←tensor_pow,←tensor_mul,tensor_finrank]
  rfl

theorem tensor_zero {m : ℕ} {a : Fin m → F} {x : Fin m → T}
    (hx : (∑ i, algebraMap F T (a i) * x i ^ 2) = 0) :
    let j : T →ₐ[F] E ⊗[F] T := Algebra.TensorProduct.includeRight
    (∑ i, algebraMap E (E ⊗[F] T) (algebraMap F E (a i)) * j (x i) ^ 2) = 0 := by
  intro j
  have hh := congrArg j hx
  simpa only [map_sum,map_mul,map_pow,map_zero,AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply F E (E ⊗[F] T)] using hh

end Kap15.Hilbert
