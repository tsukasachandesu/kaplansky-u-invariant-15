import H4DeformQuadratic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Rat.Cast.CharZero

/-! # Even and odd weights inside the image algebra of a ratio chart -/
noncomputable section
open Module Polynomial
namespace H4.LM.Corrected.Pencil.Parity
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  (σ : A →ₐ[k] A) (u : k)

/-- Weight classes are taken inside the image algebra, not in the ambient space. -/
def weights (r : ℤ) : Submodule k A :=
  ⨆ i ∈ {j : ℤ | j % 2 = r}, Module.End.eigenspace σ.toLinearMap (u ^ i)

theorem distinct (hu : Function.Injective fun j : ℤ => u ^ j) :
    Disjoint (weights σ u 0) (weights σ u 1) := by
  have h := (Module.End.eigenspaces_iSupIndep σ.toLinearMap).comp hu
  apply h.disjoint_biSup_biSup
  exact Set.disjoint_left.mpr fun _ h₀ h₁ => zero_ne_one (Eq.trans (Eq.symm h₀) h₁)

theorem eigen_mem {x : A} {i r : ℤ} (hi : i % 2 = r) (hx : σ x = u ^ i • x) :
    x ∈ weights σ u r := by
  unfold weights
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    (Module.End.mem_eigenspace_iff.mpr hx))

theorem weights_induction {r : ℤ} {P : A → Prop} {x : A} (hx : x ∈ weights σ u r)
    (gen : ∀ (i : ℤ), i % 2 = r → ∀ a : A, σ a = u^i • a → P a)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) : P x := by
  unfold weights at hx
  refine Submodule.iSup_induction (motive := P) _ hx ?_ zero add
  intro i a ha
  refine Submodule.iSup_induction (motive := P) _ ha ?_ zero add
  intro hi b hb
  exact gen i hi b (Module.End.mem_eigenspace_iff.mp hb)

theorem weights_mul (hu : u ≠ 0) {x y : A} {r s : ℤ}
    (hx : x ∈ weights σ u r) (hy : y ∈ weights σ u s) :
    x*y ∈ weights σ u ((r+s)%2) := by
  refine weights_induction σ u (P := fun a => a*y ∈ weights σ u ((r+s)%2)) hx ?_
    (by simp) (fun a b ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
  intro i hi a ea
  refine weights_induction σ u (P := fun b => a*b ∈ weights σ u ((r+s)%2)) hy ?_
    (by simp) (fun b c hb hc => by rw [mul_add]; exact Submodule.add_mem _ hb hc)
  intro j hj b eb
  apply eigen_mem σ u (i := i+j) (by omega)
  rw [map_mul,ea,eb,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,zpow_add₀ hu]

theorem even_adjoin (hu : u ≠ 0) {S : Set A} (gens : ∀ x ∈ S, x ∈ weights σ u 0)
    {x : A} (hx : x ∈ Algebra.adjoin k S) : x ∈ weights σ u 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact gens x h
  | algebraMap r => exact eigen_mem σ u (i := 0) rfl (by simp)
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | mul _ _ _ _ ha hb => simpa only [zero_add,Int.zero_emod] using weights_mul σ u hu (r := 0) (s := 0) ha hb

theorem powers_two [CharZero k] : Function.Injective fun j : ℤ => (2:k) ^ j := by
  intro i j h
  apply zpow_right_injective₀ (by norm_num : (0:ℚ) < 2) (by norm_num)
  apply Rat.cast_injective (α := k)
  simpa only [Rat.cast_zpow,Rat.cast_ofNat] using h

variable {R : Type} [CommRing R]

theorem even_expand (hu : u ≠ 0) (f : R[X] →+* A)
    (hc : ∀ a, f (Polynomial.C a) ∈ weights σ u 0) (hz : f X ∈ weights σ u 1)
    (p : R[X]) : f (expand R 2 p) ∈ weights σ u 0 := by
  have mul {a b : A} (ha : a ∈ weights σ u 0) (hb : b ∈ weights σ u 0) :
      a*b ∈ weights σ u 0 := by
    simpa only [zero_add,Int.zero_emod] using weights_mul σ u hu (r := 0) (s := 0) ha hb
  have sq : f (expand R 2 X) ∈ weights σ u 0 := by
    rw [expand_X,map_pow,pow_two]
    have h := weights_mul σ u hu (r := 1) (s := 1) hz hz
    rw [show (1+1:ℤ)%2 = 0 by decide] at h
    exact h
  induction p using Polynomial.induction_on with
  | C a => rw [expand_C]; exact hc a
  | add p q hp hq => rw [map_add,map_add]; exact Submodule.add_mem _ hp hq
  | monomial n a hp => rw [pow_succ,← mul_assoc,map_mul,map_mul]; exact mul hp sq

/-- An odd ratio and even coefficient weights force sign invariance of the kernel,
even if `-1` is not a power of the original scaling parameter. -/
theorem sign_kernel (hu : u ≠ 0) (inj : Function.Injective fun i : ℤ => u^i)
    (f : R[X] →+* A) (hc : ∀ a, f (Polynomial.C a) ∈ weights σ u 0)
    (hz : f X ∈ weights σ u 1) (p : R[X]) (hp : f p = 0) :
    f (aeval (-X : R[X]) p) = 0 := by
  obtain ⟨a,b,rfl⟩ := decompose p
  rw [map_add,map_mul] at hp
  have h := even_expand σ u hu f hc hz
  have ho := weights_mul σ u hu (r := 1) (s := 0) hz (h b)
  rw [show (1+0:ℤ)%2 = 1 by decide] at ho
  have h0 : f (expand R 2 a) = 0 := by
    change f (expand R 2 a) ∈ (⊥ : Submodule k A)
    apply (distinct σ u inj).le_bot
    exact ⟨h a,by rw [eq_neg_of_add_eq_zero_left hp]; exact Submodule.neg_mem _ ho⟩
  rw [h0,zero_add] at hp
  rw [map_add,sign_expand,map_mul,aeval_X,sign_expand,map_add,map_mul,map_neg,neg_mul,h0,hp,
    neg_zero,zero_add]

/-- A nonempty integral affine chart with a diagonal scaling.  The coefficient
subalgebra may have nontrivial action, provided its generators have even weights. -/
theorem scaled_chart [CharZero k] [Algebra k R] [Algebra.FiniteType k R]
    (u : k) (hu : u ≠ 0) (inj : Function.Injective fun i : ℤ => u^i)
    (J : Ideal R[X]) [J.IsPrime] [Algebra.Smooth k (R[X] ⧸ J)] (hx : X ∉ J)
    (σ : (R[X] ⧸ J) →ₐ[k] (R[X] ⧸ J)) (S : Set (R[X] ⧸ J))
    (gen : ∀ a, Ideal.Quotient.mk J (Polynomial.C a) ∈ Algebra.adjoin k S)
    (ev : ∀ x ∈ S, ∃ i : ℤ, i % 2 = 0 ∧ σ x = u^i • x)
    (od : ∃ i : ℤ, i % 2 = 1 ∧ σ (Ideal.Quotient.mk J X) = u^i • Ideal.Quotient.mk J X) :
    Algebra.Smooth k (R[X] ⧸ downIdeal J) ∧
    Ideal.map (expand R 2) (downIdeal J) = J ∧ (squareMap J).Finite ∧ (squareMap J).Flat ∧
    (letI := (squareMap J).toAlgebra
     Module.finrank (R[X] ⧸ downIdeal J) (R[X] ⧸ J) = 2) := by
  have even (a : R) : Ideal.Quotient.mk J (Polynomial.C a) ∈ weights σ u 0 := by
    refine even_adjoin σ u hu ?_ (gen a)
    intro x hx
    obtain ⟨i,hi,he⟩ := ev x hx
    exact eigen_mem σ u hi he
  obtain ⟨i,hi,he⟩ := od
  apply smooth_ratio J hx
  intro p hp
  exact Ideal.Quotient.eq_zero_iff_mem.mp (sign_kernel σ u hu inj (Ideal.Quotient.mk J)
    even (eigen_mem σ u hi he) p (Ideal.Quotient.eq_zero_iff_mem.mpr hp))

#print axioms distinct
#print axioms powers_two
#print axioms sign_kernel
#print axioms scaled_chart
end H4.LM.Corrected.Pencil.Parity
end
