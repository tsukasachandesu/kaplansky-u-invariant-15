import WeakParity
import GeneralCut4
import SeqInduction

/-! Recovering a first difference from a hyperplane quotient.
Only the generators of the hyperplane need to be retained once high
powers of the original coordinates are controlled. -/

namespace Kap15.Hilbert.Cone
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {V J U X : Submodule F T} {N : ℕ} {x y : T}

theorem slice_sup (hJ : J ≤ V) (hX : X ≤ V)
    (h : V^(N+1) = (J ⊔ X)*V^N) (U : Submodule F T) (n : ℕ) :
    V^(N+n+1)*U = J^n * (V^(N+1)*U) ⊔ X * (V^(N+n)*U) := by
  induction n with
  | zero =>
    symm
    rw [Nat.add_zero,pow_zero,one_mul,sup_eq_left]
    rw [pow_succ',mul_assoc]
    exact mul_le_mul' hX le_rfl
  | succ n ih =>
    have he : V^(N+n+1+1) = (J ⊔ X)*V^(N+n+1) := by
      rw [show N+n+1+1=N+1+(n+1) by omega,pow_add,h,mul_assoc,←pow_add,Nat.add_assoc]
    rw [← Nat.add_assoc,he,mul_assoc,Submodule.sup_mul,ih,pow_succ' J n,mul_assoc J (J^n)]
    rw [Submodule.mul_sup,←ih,sup_assoc]
    congr 1
    rw [sup_eq_right]
    rw [mul_left_comm,pow_succ' V (N+n),mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' hJ le_rfl)

theorem slice_data (hv : V.FG) (hj : J.FG) (hu : U.FG)
    (hJ : J ≤ V) (hx : x ∈ V) (hx0 : x ≠ 0) (hy : y ∈ V)
    (h : V^(N+1) = (J ⊔ F ∙ x)*V^N) :
    ∃ (B : Submodule F T) (Z : ℕ → Submodule F T), B.FG ∧ Coherent J Z ∧
      (∀ i, Z i ≤ J^i * B) ∧
      (∀ i u, u ∈ J^i * B → (x*y)*u ∈ J^(i+2)*B → (x*y)*u ∈ Z (i+2)) ∧
      (∀ i, dim (J^i * B) - dim (Z i) = diff (sectionDim V U) (N+i)) := by
  let X := F ∙ x
  have hX : X ≤ V := span_le.mpr (Set.singleton_subset_iff.mpr hx)
  let B := V^(N+1)*U
  let C (i : ℕ) := J^i * B
  let A (i : ℕ) := X * (V^(N+i)*U)
  have hB : B.FG := ((hv.pow _).mul hu)
  have he (i) : V^(N+i+1)*U = C i ⊔ A i := slice_sup hJ hX h U i
  refine ⟨B,fun i => C i ⊓ A i,hB,?_,fun _ => inf_le_left,?_,?_⟩
  · intro i
    change J * (C i ⊓ A i) ≤ C (i+1) ⊓ A (i+1)
    apply le_inf
    · unfold C
      rw [pow_succ',mul_assoc]
      exact mul_le_mul' le_rfl inf_le_left
    · refine le_trans (mul_le_mul' hJ (show C i ⊓ A i ≤ A i from inf_le_right)) ?_
      unfold A
      rw [mul_left_comm,←Nat.add_assoc,pow_succ' V (N+i),mul_assoc]
  · intro i u hu
    intro hc
    · refine ⟨hc,?_⟩
      rw [mul_assoc]
      apply Submodule.mul_mem_mul (show x ∈ X from Submodule.mem_span_singleton_self _)
      have hu' : u ∈ V^(N+i+1)*U := by rw [he i];exact (show C i ≤ C i ⊔ A i from le_sup_left) hu
      rw [show N+(i+2)=N+i+1+1 by omega,pow_succ' V (N+i+1),mul_assoc]
      exact Submodule.mul_mem_mul hy hu'
  · intro i
    have hdim := dim_sup (C i) (A i) ((hj.pow i).mul hB)
      ((fg_span_singleton x).mul ((hv.pow _).mul hu))
    rw [←he i, show dim (A i) = dim (V^(N+i)*U) from dim_mul hx0 _] at hdim
    change dim (C i) - dim (C i ⊓ A i) = dim (V^(N+i+1)*U) - dim (V^(N+i)*U)
    omega

end Kap15.Hilbert.Cone
