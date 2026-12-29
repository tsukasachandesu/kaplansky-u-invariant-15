import Mathlib

/-!
# Affine coordinate rings from powers of a linear system

If s is a nonzero member of V, the chart is the subalgebra of the
ambient field formed by all homogeneous fractions v/s^m with v in V^m.
The section by h is its quotient by the single element h/s.
-/

namespace Kap15.Curve
open Module
variable {E L : Type} [Field E] [Field L] [Algebra E L] {V : Submodule E L}

structure Axis (V : Submodule E L) where
  val : L
  mem : val ∈ V
  nz : val ≠ 0

theorem pow_product {a b : L} {n k : ℕ} (ha : a ∈ V^n) (hb : b ∈ V^k) :
    a*b ∈ V^(n+k) := by
  rw [pow_add]
  exact Submodule.mul_mem_mul ha hb

theorem step_mem {a b : L} {n : ℕ} (ha : a ∈ V^n) (hb : b ∈ V) : a*b ∈ V^(n+1) := by
  rw [pow_succ]
  exact Submodule.mul_mem_mul ha hb

theorem powers_finite (hV : V.FG) (n : ℕ) : FiniteDimensional E (V^n : Submodule E L) :=
  Module.Finite.of_fg (hV.pow n)

namespace Axis
variable (s : Axis V)

def chart : Subalgebra E L where
  carrier := {z | ∃ n : ℕ, z*s.val^n ∈ V^n}
  add_mem' := by
    rintro z w ⟨n,hn⟩ ⟨k,hk⟩
    refine ⟨n+k,?_⟩
    rw [add_mul]
    apply Submodule.add_mem
    · rw [pow_add s.val,←mul_assoc]
      exact pow_product hn (V.pow_mem_pow s.mem k)
    · rw [Nat.add_comm,pow_add s.val,←mul_assoc]
      exact pow_product hk (V.pow_mem_pow s.mem n)
  mul_mem' := by
    rintro z w ⟨n,hn⟩ ⟨k,hk⟩
    refine ⟨n+k,?_⟩
    rw [pow_add s.val,mul_mul_mul_comm]
    exact pow_product hn hk
  algebraMap_mem' c := by
    refine ⟨0,?_⟩
    rw [pow_zero s.val,mul_one,pow_zero V,Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.one_le.mp le_rfl)

noncomputable def lift (n : ℕ) : (V^n : Submodule E L) →ₗ[E] s.chart where
  toFun x := ⟨x.val / s.val^n,n,by rw [div_mul_cancel₀ _ (pow_ne_zero n s.nz)];exact x.property⟩
  map_add' _ _ := Subtype.ext (add_div _ _ _)
  map_smul' c x := by
    apply Subtype.ext
    change (c • (x : L)) / s.val^n = c • ((x : L) / s.val^n)
    rw [Algebra.smul_def,Algebra.smul_def,mul_div_assoc]

noncomputable def linear : V →ₗ[E] s.chart where
  toFun x := ⟨x.val / s.val,1,by rw [pow_one,pow_one,div_mul_cancel₀ _ s.nz];exact x.property⟩
  map_add' _ _ := Subtype.ext (add_div _ _ _)
  map_smul' c x := by
    apply Subtype.ext
    change (c • (x : L)) / s.val = c • ((x : L) / s.val)
    rw [Algebra.smul_def,Algebra.smul_def,mul_div_assoc]

theorem linear_self : s.linear ⟨s.val,s.mem⟩ = 1 := Subtype.ext (div_self s.nz)

theorem lift_coe (n : ℕ) (x : (V^n : Submodule E L)) :
    (s.lift n x).val = x.val / s.val^n := rfl

theorem linear_coe (x : V) : (s.linear x).val = x.val / s.val := rfl

theorem lift_total (z : s.chart) : ∃ (n : ℕ) (x : (V^n : Submodule E L)), s.lift n x = z := by
  obtain ⟨n,hn⟩ := z.property
  exact ⟨n,⟨_,hn⟩,Subtype.ext (mul_div_cancel_right₀ _ (pow_ne_zero n s.nz))⟩

noncomputable abbrev Cut (h : V) := s.chart ⧸ Ideal.span ({s.linear h} : Set s.chart)

noncomputable def proj (h : V) : s.chart →ₐ[E] s.Cut h :=
  Ideal.Quotient.mkₐ E (Ideal.span ({s.linear h} : Set s.chart))

theorem proj_zero (h : V) (z : s.chart) : s.proj h z = 0 ↔ s.linear h ∣ z :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem proj_surj (h : V) : Function.Surjective (s.proj h) :=
  Ideal.Quotient.mk_surjective

noncomputable def stage (h : V) (n : ℕ) : (V^n : Submodule E L) →ₗ[E] s.Cut h :=
  (s.proj h).toLinearMap.comp (s.lift n)

theorem stage_val (h : V) (n : ℕ) (x : (V^n : Submodule E L)) :
    s.stage h n x = s.proj h (s.lift n x) := rfl

theorem total (h : V) (z : s.Cut h) : ∃ n, z ∈ LinearMap.range (s.stage h n) := by
  obtain ⟨t,rfl⟩ := s.proj_surj h z
  obtain ⟨n,x,rfl⟩ := s.lift_total t
  exact ⟨n,x,rfl⟩

end Axis
end Kap15.Curve
