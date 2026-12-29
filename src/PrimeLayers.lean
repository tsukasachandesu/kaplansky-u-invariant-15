import GrowthParity
import PairQuotient

/-!
# Dehomogenizing a homogeneous prime

Only the spaces in a fixed degree are needed. They sit in the common
field T, and division by the powers of one linear form computes the
affine coordinate ring of a chart of the prime quotient.
-/
noncomputable section
namespace Kap15.Hilbert
open Submodule Module Kap15.Hilbert.Graded
open scoped Pointwise

variable {F T : Type} [Field F] [Field T] [Algebra F T]
    {V : Submodule F T} {I : ℕ → Submodule F T}

structure PrimeLayers (V : Submodule F T) (I : ℕ → Submodule F T) : Prop where
  coh : Coherent V I
  le : ∀ n, I n ≤ V^n
  proper : (1:T) ∉ I 0
  prime : ∀ {m n : ℕ} {x y : T}, x ∈ V^m → y ∈ V^n → x*y ∈ I (m+n) →
    x ∈ I m ∨ y ∈ I n

theorem coherent_algebra (V : Submodule F T) : Coherent V (fun n => V^n) := by
  intro n
  dsimp only
  rw [pow_succ']
  exact le_rfl

theorem Coherent.product (hi : Coherent V I) {m n : ℕ} {x y : T}
    (hx : x ∈ V^m) (hy : y ∈ I n) : x*y ∈ I (m+n) := by
  rw [Nat.add_comm]
  exact hi.pow n m (smul_mem_smul hx hy)

def fractionsOf (I : ℕ → Submodule F T) (t : T) : Set T :=
  {x | ∃ n : ℕ, x * t^n ∈ I n}

variable {t : T}

theorem fraction_add (hi : Coherent V I) (ht : t ∈ V) {x y : T}
    (hx : x ∈ fractionsOf I t) (hy : y ∈ fractionsOf I t) :
    x+y ∈ fractionsOf I t := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m+n,?_⟩
  rw [add_mul,pow_add]
  apply add_mem
  · rw [←mul_assoc,mul_comm _ (t^n),Nat.add_comm]
    exact hi.product (Submodule.pow_mem_pow V ht n) hm
  · rw [mul_left_comm]
    exact hi.product (Submodule.pow_mem_pow V ht m) hn

theorem fraction_mul (hi : Coherent V I) {x y : T}
    (hx : x ∈ fractionsOf (fun n => V^n) t) (hy : y ∈ fractionsOf I t) :
    x*y ∈ fractionsOf I t := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m+n,?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact hi.product hm hn

def homogeneousChart (V : Submodule F T) {t : T} (ht : t ∈ V) : Subalgebra F T where
  carrier := fractionsOf (fun n => V^n) t
  mul_mem' := fraction_mul (coherent_algebra V)
  add_mem' := fraction_add (coherent_algebra V) ht
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  algebraMap_mem' r := ⟨0,by
    simp only [pow_zero,mul_one]
    simpa only [Algebra.smul_def,mul_one] using (1 : Submodule F T).smul_mem r
      (Submodule.one_le.mp le_rfl)⟩

def PrimeLayers.affineIdeal (h : PrimeLayers V I) (ht : t ∈ V) :
    Ideal (homogeneousChart V ht) where
  carrier := {x | x.val ∈ fractionsOf I t}
  add_mem' := fun ha hb => fraction_add h.coh ht ha hb
  zero_mem' := ⟨0,by simp⟩
  smul_mem' x _ hy := fraction_mul h.coh x.property hy

theorem PrimeLayers.pow_avoid (h : PrimeLayers V I) (ht : t ∈ V)
    (hne : t ∉ I 1) (n : ℕ) : t^n ∉ I n := by
  induction n with
  | zero => rw [pow_zero]; exact h.proper
  | succ n ih =>
    rw [pow_succ]
    intro e
    exact (h.prime (Submodule.pow_mem_pow V ht n) (show t ∈ V^1 by rwa [pow_one]) e).elim ih hne

theorem PrimeLayers.mem_fraction (h : PrimeLayers V I) (ht : t ∈ V)
    (hne : t ∉ I 1) {x : T} {n : ℕ} (hx : x*t^n ∈ V^n) :
    x ∈ fractionsOf I t ↔ x*t^n ∈ I n := by
  refine ⟨?_, fun he => ⟨n,he⟩⟩
  rintro ⟨m,hm⟩
  have hi : (x*t^n)*t^m ∈ I (n+m) := by
    rw [mul_assoc,mul_left_comm]
    exact h.coh.product (Submodule.pow_mem_pow V ht n) hm
  exact (h.prime hx (Submodule.pow_mem_pow V ht m) hi).resolve_right (h.pow_avoid ht hne m)

theorem PrimeLayers.affine_prime (h : PrimeLayers V I) (ht : t ∈ V)
    (hne : t ∉ I 1) : (h.affineIdeal ht).IsPrime := by
  apply Ideal.isPrime_iff.mpr
  constructor
  · intro he
    have hm : (1 : homogeneousChart V ht) ∈ h.affineIdeal ht := he ▸ mem_top
    obtain ⟨n,hn⟩ := hm
    exact h.pow_avoid ht hne n (by simpa using hn)
  · intro x y he
    obtain ⟨m,hm⟩ := x.property
    obtain ⟨n,hn⟩ := y.property
    have hxy : x.val*y.val*t^(m+n) ∈ V^(m+n) := by
      rw [pow_add,pow_add,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul hm hn
    have hi := (h.mem_fraction ht hne hxy).mp (show x.val*y.val ∈ fractionsOf I t from he)
    rw [pow_add,mul_mul_mul_comm] at hi
    exact (h.prime hm hn hi).imp (fun h => ⟨m,h⟩) (fun h => ⟨n,h⟩)

end Kap15.Hilbert
