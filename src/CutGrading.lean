import Mathlib

/-! Scalar dilation on a cone. -/
noncomputable section
namespace Kap15.Moving
open Polynomial Submodule
open scoped Pointwise
variable {K A σ ι κ : Type} [Field K] [CommRing A] [Algebra K A]

structure Dilation (K : Type) [Field K] {A σ : Type} [CommRing A] [Algebra K A]
    (x : σ → A) where
  toAlgHom : A →ₐ[K] A[X]
  coord : ∀ i, toAlgHom (x i) = C (x i) * X
  generates : Algebra.adjoin K (Set.range x) = ⊤

namespace Dilation
variable {x : σ → A} (D : Dilation K x)

abbrev layer (K : Type) [Field K] {A σ : Type} [CommRing A] [Algebra K A]
    (x : σ → A) (n : ℕ) := (span K (Set.range x)) ^ n

theorem scalar (c : K) : D.toAlgHom (algebraMap K A c) = C (algebraMap K A c) :=
  D.toAlgHom.commutes c

theorem linear {f : A} (hf : f ∈ span K (Set.range x)) : D.toAlgHom f = C f * X := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact D.coord i
  | zero => simp
  | add y z _ _ hy hz => rw [map_add,map_add,hy,hz,add_mul]
  | smul c y _ hy =>
    rw [Algebra.smul_def,map_mul,map_mul,scalar,hy,mul_assoc]

theorem homogeneous {f : A} {n : ℕ} (hf : f ∈ layer K x n) :
    D.toAlgHom f = C f * X ^ n := by
  refine Submodule.pow_induction_on_left' _ (C := fun i y _ =>
    D.toAlgHom y = C y * X ^ i) ?_ ?_ ?_ hf
  · intro r
    rw [pow_zero,mul_one,scalar]
  · intro y z i _ _ hy hz
    rw [map_add,map_add,hy,hz,add_mul]
  · intro m hm i y _ hy
    rw [map_mul,map_mul,D.linear hm,hy,pow_succ]
    ring

theorem piece (f : A) (n : ℕ) :
    (D.toAlgHom f).coeff n ∈ layer K x n := by
  have hf : f ∈ Algebra.adjoin K (Set.range x) := by rw [D.generates]; trivial
  induction hf using Algebra.adjoin_induction generalizing n with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [D.coord,coeff_C_mul_X]
    split
    · subst n
      rw [layer,pow_one]
      exact subset_span (Set.mem_range_self i)
    · exact zero_mem _
  | algebraMap r =>
    rw [scalar,coeff_C]
    split
    · subst n
      rw [layer,pow_zero]
      exact Submodule.algebraMap_mem r
    · exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add,coeff_add]
    exact add_mem (hy n) (hz n)
  | mul y z _ _ hy hz =>
    rw [map_mul,coeff_mul]
    apply Submodule.sum_mem
    intro ij hij
    have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← he,layer,pow_add]
    exact mul_mem_mul (hy _) (hz _)

theorem layer_ideal {f : A} {n : ℕ} (hf : f ∈ layer K x n) :
    f ∈ (Ideal.span (Set.range x)) ^ n := by
  have h (m : A) (hm : m ∈ span K (Set.range x)) : m ∈ Ideal.span (Set.range x) := by
    induction hm using Submodule.span_induction with
    | mem y hy => exact Ideal.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hy
  refine Submodule.pow_induction_on_left' _ (C := fun i y _ =>
    y ∈ Ideal.span (Set.range x) ^ i) ?_ ?_ ?_ hf
  · intro r
    simp
  · exact fun _ _ _ _ _ hy hz => add_mem hy hz
  · intro m hm i y _ hy
    rw [pow_succ']
    exact Ideal.mul_mem_mul (h m hm) hy

def part (n : ℕ) (v : ι → A) : ι → A := fun i => (D.toAlgHom (v i)).coeff n

theorem part_self {n : ℕ} {v : ι → A} (h : ∀ i, v i ∈ layer K x n) :
    D.part n v = v := by
  ext i
  simp only [part,D.homogeneous (h i),coeff_C_mul_X_pow,if_true]

theorem part_add (n : ℕ) (v w : ι → A) :
    D.part n (v+w) = D.part n v + D.part n w := by
  ext i
  simp [part]

theorem part_smul (n : ℕ) (a : A) (v : ι → A) :
    D.part n (a • v) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (D.toAlgHom a).coeff p.1 • D.part p.2 v := by
  ext i
  simp [part,coeff_mul,Finset.sum_apply]

theorem part_layer {d : ℕ} {v : ι → A} (hv : ∀ i, v i ∈ layer K x d)
    (n : ℕ) (c : A) : D.part (n+d) (c • v) = (D.toAlgHom c).coeff n • v := by
  ext i
  simp only [part, Pi.smul_apply,smul_eq_mul,map_mul,D.homogeneous (hv i),
    ← mul_assoc,coeff_mul_X_pow,coeff_mul_C]

#print axioms part_layer
end Dilation
end Kap15.Moving
end

