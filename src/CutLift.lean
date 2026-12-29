import CutExact
import CutBase

/-! Base change for homogeneous cuts. -/
noncomputable section
namespace Kap15.Moving
open scoped Pointwise TensorProduct
open Submodule
variable {F A B σ τ : Type} [Field F] [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
  (E : Type) [Field E] [Algebra F E] {x : σ → A} {y : τ → B}

abbrev injR (F E A : Type) [Field F] [Field E] [Algebra F E] [CommRing A] [Algebra F A] :
    A →ₐ[F] E ⊗[F] A := Algebra.TensorProduct.includeRight

abbrev liftCoords (F E : Type) [Field F] [Field E] [Algebra F E] {A σ : Type}
    [CommRing A] [Algebra F A] (x : σ → A) : σ → E ⊗[F] A :=
  injR F E A ∘ x

def Dilation.extend (D : Dilation F x) : Dilation E (liftCoords F E x) where
  toAlgHom := AlgHom.liftEquiv F E A _ ((Polynomial.mapAlgHom (injR F E A)).comp D.toAlgHom)
  coord i := by
    change (AlgHom.liftEquiv F E A _ _) (1 ⊗ₜ[F] (x i)) = _
    simp [D.coord,liftCoords,injR]
  generates := by
    rw [liftCoords, Set.range_comp]
    exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ D.generates

theorem Dilation.noetherian [Finite σ] (D : Dilation F x) : IsNoetherianRing A := by
  haveI : Algebra.FiniteType F A :=
    ⟨Subalgebra.fg_def.mpr ⟨_,Set.finite_range x,D.generates⟩⟩
  exact Algebra.FiniteType.isNoetherianRing F _

abbrev extendMap (f : A →ₐ[F] B) : E ⊗[F] A →ₐ[E] E ⊗[F] B :=
  AlgHom.liftEquiv F E A _ ((injR F E B).comp f)

@[simp] theorem extendMap_right (f : A →ₐ[F] B) (a : A) :
    extendMap E f (injR F E A a) = injR F E B (f a) := by
  simp [extendMap,injR]

theorem lift_span {a : A} (ha : a ∈ span F (Set.range x)) :
    injR F E A a ∈ span E (Set.range (liftCoords F E x)) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact subset_span (Set.mem_range_self (f := liftCoords F E x) i)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [map_smul,← IsScalarTower.algebraMap_smul E]
    exact Submodule.smul_mem _ _ ha

theorem extendMap_span {f : A →ₐ[F] B} (hx : ∀ i, f (x i) ∈ span F (Set.range y)) :
    ∀ i, extendMap E f (liftCoords F E x i) ∈ span E (Set.range (liftCoords F E y)) := by
  intro i
  simp only [liftCoords,Function.comp_apply,extendMap_right]
  exact lift_span E (hx i)

theorem extendMap_linear (f : A →ₐ[F] B) :
    (extendMap E f).toLinearMap = f.toLinearMap.baseChange E := by
  ext a
  simp [extendMap,injR]

theorem extendMap_surj {f : A →ₐ[F] B} (hf : Function.Surjective f) :
    Function.Surjective (extendMap E f) := by
  change Function.Surjective (extendMap E f).toLinearMap
  rw [extendMap_linear]
  exact LinearMap.baseChange_surjective E hf

theorem regular_tensor {h : A} (hh : Function.Injective (fun a : A => h*a)) :
    Function.Injective (fun a : E ⊗[F] A => injR F E A h * a) := by
  have hid : LinearMap.mulLeft E (injR F E A h) = (LinearMap.mulLeft F h).baseChange E := by
    ext a
    simp [injR,Algebra.TensorProduct.tmul_mul_tmul]
  change Function.Injective (LinearMap.mulLeft E (injR F E A h))
  rw [hid]
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := E)
    (LinearMap.mulLeft F h) hh

theorem extendMap_kernel {h : A} (f : A →ₐ[F] B) (he : ∀ a, f a = 0 ↔ h ∣ a) :
    ∀ a, extendMap E f a = 0 ↔ injR F E A h ∣ a := by
  have hex : Function.Exact (LinearMap.mulLeft F h) f.toLinearMap := by
    intro a
    change f a = 0 ↔ ∃ b, h * b = a
    rw [he]
    exact exists_congr fun _ => eq_comm
  have hi : Function.Exact ((LinearMap.mulLeft F h).baseChange E)
      (f.toLinearMap.baseChange E) := Module.Flat.lTensor_exact E hex
  have hid : LinearMap.mulLeft E (injR F E A h) = (LinearMap.mulLeft F h).baseChange E := by
    ext a
    simp [injR,Algebra.TensorProduct.tmul_mul_tmul]
  rw [← hid, ← extendMap_linear] at hi
  intro a
  have hi' : extendMap E f a = 0 ↔ ∃ b, injR F E A h * b = a := hi a
  rw [hi']
  exact exists_congr fun _ => eq_comm

#print axioms extendMap_kernel
#print axioms Dilation.extend
#print axioms extendMap_surj
#print axioms regular_tensor
end Kap15.Moving
end

