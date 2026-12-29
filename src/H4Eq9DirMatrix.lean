import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Order.Basic

/-! # 式 (9)　接方向の検出で使う行列恒等式

担当：Claude（`H4Eq9Split.md`）。可換環上の計算だけで、幾何は使わない。

`V` は 15 次元の座標、`U` は 6 本の列、`T` は最後の 3 本の添字。 -/

namespace H4.Stacks433.Eq9Dir
open Matrix
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] {U V T : Type*} [Fintype U] [Fintype V] [Fintype T]
  [DecidableEq U] [DecidableEq V] [DecidableEq T]

/-- `A = E C` と左逆 `B A = 1` から係数行列 `C` は可逆。 -/
theorem basis_unit {E : Matrix V U R} {C : Matrix U U R} {B : Matrix U V R} {A : Matrix V U R}
    (hA : A = E * C) (hB : B * A = 1) : IsUnit C := by
  have h : (B * E) * C = 1 := by rw [Matrix.mul_assoc, ← hA, hB]
  exact ⟨⟨C, B * E, mul_eq_one_comm.mp h, h⟩, rfl⟩

/-- 双対行 `B` と対角形式 `D` から作る、`A` に直交する相手の列。 -/
def extW (D : V → Rˣ) (B : Matrix U V R) : Matrix V U R :=
  diagonal (fun a => (((D a)⁻¹ : Rˣ) : R)) * Bᵀ

/-- `A` に対する内積の行。 -/
def extd (D : V → Rˣ) (A : Matrix V U R) : Matrix U V R :=
  Aᵀ * diagonal (fun a => (D a : R))

/-- 12 本に拡張するための行。元の `B` はそのまま残す。 -/
def extB (B : Matrix U V R) (W : Matrix V U R) (d : Matrix U V R) : Matrix U V R :=
  B - (B * W) * d

section Twelve
variable {D : V → Rˣ} {A : Matrix V U R} {B : Matrix U V R}
    (iso : Aᵀ * diagonal (fun a => (D a : R)) * A = 0) (dual : B * A = 1)

omit [Fintype U] [DecidableEq T] in
include iso in
theorem extd_A : extd D A * A = 0 := iso

omit [Fintype T] [DecidableEq T] in
include dual in
theorem extd_W : extd D A * extW D B = 1 := by
  have h : diagonal (fun a => (D a : R)) * diagonal (fun a => (((D a)⁻¹ : Rˣ) : R)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun a => (D a).mul_inv)
  calc Aᵀ * diagonal (fun a => (D a : R)) * (diagonal (fun a => (((D a)⁻¹ : Rˣ) : R)) * Bᵀ)
      = Aᵀ * (diagonal (fun a => (D a : R)) * diagonal (fun a => (((D a)⁻¹ : Rˣ) : R))) * Bᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (B * A)ᵀ := by rw [h, Matrix.mul_one, transpose_mul]
    _ = 1 := by rw [dual, transpose_one]

include dual in
theorem extB_W : extB B (extW D B) (extd D A) * extW D B = 0 := by
  rw [extB, Matrix.sub_mul, Matrix.mul_assoc (B * extW D B), extd_W dual, Matrix.mul_one, sub_self]

include iso dual in
theorem extB_A : extB B (extW D B) (extd D A) * A = 1 := by
  rw [extB, Matrix.sub_mul, Matrix.mul_assoc (B * extW D B), extd_A iso, Matrix.mul_zero,
    sub_zero, dual]
end Twelve

/-- 15 本の双対系では左逆と右逆が一致する。 -/
theorem complete (e : U ⊕ U ⊕ T ≃ V) {A W : Matrix V U R} {Z : Matrix V T R}
    {B d : Matrix U V R} {c : Matrix T V R}
    (BA : B * A = 1) (BW : B * W = 0) (BZ : B * Z = 0)
    (dA : d * A = 0) (dW : d * W = 1) (dZ : d * Z = 0)
    (cA : c * A = 0) (cW : c * W = 0) (cZ : c * Z = 1) :
    A * B + W * d + Z * c = 1 := by
  have h : fromRows B (fromRows d c) * fromCols A (fromCols W Z) = 1 := by
    rw [fromRows_mul_fromCols, mul_fromCols, fromRows_mul, fromRows_mul_fromCols,
      BA, BW, BZ, dA, dW, dZ, cA, cW, cZ]
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [fromBlocks, fromCols, fromRows, one_apply] <;> rfl
  have k := (mul_eq_one_comm_of_equiv e).mp h
  rw [fromCols_mul_fromRows, fromCols_mul_fromRows] at k
  rw [← k, add_assoc]

/-- 直交式 `Eᵀ D E = 0` を微分すると `d J` は交代行列になる。 -/
theorem skew {D : V → R} {E δE : Matrix V U R}
    (diff : δEᵀ * diagonal D * E + Eᵀ * diagonal D * δE = 0) (C : Matrix U U R) :
    let d := (E * C)ᵀ * diagonal D
    d * (δE * C) + (d * (δE * C))ᵀ = 0 := by
  intro d
  have e : d * (δE * C) + (d * (δE * C))ᵀ =
      Cᵀ * (δEᵀ * diagonal D * E + Eᵀ * diagonal D * δE) * C := by
    simp only [d, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]
    rw [add_comm]
  rw [e, diff, Matrix.mul_zero, Matrix.zero_mul]

/-- 交代行列は、狭義の片側が零で 2 が単元なら零。 -/
theorem zero_of_skew [LinearOrder U] {M : Matrix U U R} (two : IsUnit (2 : R))
    (skew : M + Mᵀ = 0) (lower : ∀ i j, j < i → M j i = 0) : M = 0 := by
  have h (i j) : M i j + M j i = 0 := by
    have := congrFun (congrFun skew i) j
    simpa using this
  ext i j
  rw [Matrix.zero_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact lower j i hij
  · have e : (2 : R) * M i i = 0 := by rw [two_mul]; exact h i i
    exact two.mul_right_eq_zero.mp e
  · have e := h i j
    rw [lower i j hij, add_zero] at e
    exact e

/-- 34 本の切断がすべて消える点では `J = 0`。 -/
theorem vanish {A W : Matrix V U R} {Z : Matrix V T R} {B d : Matrix U V R} {c : Matrix T V R}
    (one : A * B + W * d + Z * c = 1) {J : Matrix V U R} {Q : Matrix U V R} {C : Matrix U U R}
    (unit : IsUnit C) (QA : Q * A = C) (QJ : Q * J = 0) (dJ : d * J = 0) (cJ : c * J = 0) :
    J = 0 := by
  have e : J = A * (B * J) := by
    conv_lhs => rw [← Matrix.one_mul J, ← one]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      dJ, cJ, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero]
  have h : C * (B * J) = 0 := by rw [← QA, Matrix.mul_assoc, ← e, QJ]
  obtain ⟨u, rfl⟩ := unit
  have k : B * J = 0 := by
    have := congrArg (fun M => (↑u⁻¹ : Matrix U U R) * M) h
    simpa [← Matrix.mul_assoc] using this
  rw [e, k, Matrix.mul_zero]

#print axioms basis_unit
#print axioms complete
#print axioms skew
#print axioms zero_of_skew
#print axioms vanish
end H4.Stacks433.Eq9Dir
