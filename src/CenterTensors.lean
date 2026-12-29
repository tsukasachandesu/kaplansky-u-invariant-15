import Extension

/-! Centrality of the tensor factors used in the two chart bounds. -/
noncomputable section
namespace Kap15
open Algebra.TensorProduct
open scoped TensorProduct
variable {F E A B : Type} [Field F] [Field E] [Algebra F E]
    [Ring A] [Ring B] [Algebra F A] [Algebra F B]

theorem ScalarCenter.pull_right (hb : ScalarCenter F B) (x : A ⊗[F] B)
    (hx : ∀ y, x*y=y*x) :
    ∃ a : A, (includeLeft : A →ₐ[F] A ⊗[F] B) a = x := by
  have h : x ∈ Subalgebra.centralizer F
      (includeRight : B →ₐ[F] A ⊗[F] B).range :=
    (Subalgebra.mem_centralizer_iff _).mpr fun y _ => (hx y).symm
  rw [Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct] at h
  obtain ⟨w,rfl⟩ := h
  clear hx
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero,map_zero]⟩
  | add a b ha hh =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hh
    exact ⟨u+v, by rw [map_add,hu,hv,map_add]⟩
  | tmul a b =>
    obtain ⟨r,hr⟩ := hb b.val fun y => (Subalgebra.mem_center_iff.mp b.property y).symm
    refine ⟨r • a,?_⟩
    change (r • a) ⊗ₜ[F] (1:B) = a ⊗ₜ[F] b.val
    rw [TensorProduct.smul_tmul,hr,Algebra.smul_def,mul_one]

theorem ScalarCenter.tensor [Nontrivial B] (ha : ScalarCenter F A) (hb : ScalarCenter F B) :
    ScalarCenter F (A ⊗[F] B) := by
  intro x hx
  let e : A →ₐ[F] A ⊗[F] B := includeLeft
  obtain ⟨a,ha'⟩ := hb.pull_right x hx
  change e a = x at ha'
  have he : Function.Injective e :=
    includeLeft_injective (S:=F) (algebraMap F B).injective
  obtain ⟨r,hr⟩ := ha a fun y => he (by rw [map_mul,map_mul,ha',hx])
  exact ⟨r,by rw [←ha',hr,e.commutes]⟩

theorem ScalarCenter.base (E : Type) [Field E] [Algebra F E] (hb : ScalarCenter F B) :
    ScalarCenter E (E ⊗[F] B) := by
  intro x hx
  obtain ⟨r,hr⟩ := hb.pull_right x hx
  exact ⟨r,hr.symm⟩

#print axioms ScalarCenter.tensor
#print axioms ScalarCenter.base
end Kap15
end
