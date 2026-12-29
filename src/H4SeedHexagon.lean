/- SPDX-License-Identifier: Apache-2.0
   The general lift calculation extends an earlier Apache-2.0 proof.
   The normalized lift uses the scope's OGProbe1 product indexing.
   Adapted from LearnedResponseLabs/positive-geometry-lean v0.6.2,
   og/lean/OG/Defs.lean and Algebra.lean (OG.lift_eta_lift, OG.lift_isotropic).
   https://hexagonmath.org/2612.02843v1
   Changes: local namespace, Lean 4.33.1 imports, diagonal scaling and the extra
   three coordinates for OGr(6,15). See LICENSE-Apache-2.0. -/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring

/-!
# 分裂した 12 座標の等方持ち上げから 15 変数の幾何点へ

6 組の符号つき対を代数閉体上でスケールし、残り 3 座標を零にする。
元の体上の有理点を仮定しない。
-/
noncomputable section
open Matrix
namespace H4.Generic.Hexagon
set_option backward.isDefEq.respectTransparency false

abbrev Col (N : ℕ) := Fin N × Fin 2

variable {R : Type*} [CommRing R]

def lift {N : ℕ} (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Col N) R :=
  fun r c => if c.2.val = 0 then (if r = c.1 then 1 else 0) + A r c.1
             else (if r = c.1 then 1 else 0) - A r c.1

def eta (N : ℕ) : Matrix (Col N) (Col N) R :=
  Matrix.diagonal fun c => if c.2.val = 0 then 1 else -1

theorem lift_eta_lift {N : ℕ} (A : Matrix (Fin N) (Fin N) R) :
    lift A * eta N * (lift A)ᵀ = (2 : R) • (A + Aᵀ) := by
  ext r s
  have key : ∀ x : Fin N,
      ((if r = x then (1 : R) else 0) + A r x) * 1 * ((if s = x then 1 else 0) + A s x) +
        ((if r = x then 1 else 0) - A r x) * (-1) * ((if s = x then 1 else 0) - A s x) =
      2 * ((if r = x then A s x else 0) + (if s = x then A r x else 0)) := by
    intro x; split_ifs <;> ring
  rw [Matrix.mul_apply]
  simp only [eta, Matrix.mul_diagonal, Matrix.transpose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, lift, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, Fin.val_zero, Fin.val_one, if_true, show (1 : ℕ) = 0 ↔ False from by decide, if_false]
  simp only [key, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  ring

theorem lift_isotropic {N : ℕ} (A : Matrix (Fin N) (Fin N) R) (hA : Aᵀ = -A) :
    lift A * eta N * (lift A)ᵀ = (0 : Matrix (Fin N) (Fin N) R) := by
  rw [lift_eta_lift, hA, add_neg_cancel, smul_zero]

private abbrev Rows := Col 6 ⊕ Fin 3
private def idx : Rows ≃ Fin 15 := Fintype.equivOfCardEq (by decide)
private def sign (c : Col 6) (K : Type*) [Field K] : K := if c.2.val = 0 then 1 else -1

variable {K : Type*} [Field K]

private def plane (w : Col 6 → K) (A : Matrix (Fin 6) (Fin 6) K) :
    Matrix (Fin 15) (Fin 6) K :=
  Matrix.of fun i j => Sum.elim (fun c => w c * lift A j c) (fun _ => 0) (idx.symm i)

private theorem scaled_isotropic (d : Fin 15 → K) (w : Col 6 → K)
    (hw : ∀ c, w c ^ 2 * d (idx (.inl c)) = sign c K)
    (A : Matrix (Fin 6) (Fin 6) K) (ha : Aᵀ = -A) :
    (plane w A)ᵀ * diagonal d * plane w A = 0 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 6) (Fin 6) K => M i j) (lift_isotropic A ha)
  change (lift A * (eta 6 : Matrix (Col 6) (Col 6) K) * (lift A)ᵀ) i j = 0 at h
  rw [Matrix.mul_apply, ← Equiv.sum_comp idx]
  rw [Matrix.mul_apply] at h
  simp only [Matrix.mul_diagonal, transpose_apply, plane, of_apply, idx.symm_apply_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
    add_zero, Matrix.zero_apply]
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eta, Matrix.mul_diagonal, transpose_apply]
  change w c * lift A i c * d (idx (.inl c)) * (w c * lift A j c) =
    lift A i c * sign c K * lift A j c
  rw [← hw c]
  ring

/-- 代数閉体上の非退化対角形式は階数 6 の全等方枠を持つ。 -/
theorem diagonal_frame [IsAlgClosed K] (d : Fin 15 → K) (hd : ∀ i, d i ≠ 0) :
    ∃ b : Matrix (Fin 15) (Fin 6) K, b.rank = 6 ∧ bᵀ * diagonal d * b = 0 := by
  have ex (c : Col 6) : ∃ z : K, z ^ 2 * d (idx (.inl c)) = sign c K := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (sign c K / d (idx (.inl c)))
      (by decide : 0 < 2)
    exact ⟨z, by rw [hz,div_mul_cancel₀ _ (hd _)]⟩
  choose w hw using ex
  refine ⟨plane w 0, ?_, scaled_isotropic d w hw 0 (by simp)⟩
  let rows : Fin 6 → Fin 15 := fun i => idx (.inl (i,0))
  have h : (plane w 0).submatrix rows id = diagonal (fun i => w (i,0)) := by
    ext i j
    simp [rows,plane,lift,Matrix.diagonal_apply,eq_comm]
  have hn (i : Fin 6) : w (i,0) ≠ 0 := by
    intro e
    have k := hw (i,0)
    simp [e,sign] at k
  have low := (plane w 0).rank_submatrix_le rows id
  rw [h,Matrix.rank_of_isUnit (diagonal fun i : Fin 6 => w (i,0)) (by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hn i)),
    Fintype.card_fin] at low
  exact le_antisymm (by simpa using (plane w 0).rank_le_card_width) low

#print axioms diagonal_frame
end H4.Generic.Hexagon
end
