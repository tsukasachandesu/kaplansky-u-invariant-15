import Ramified

/-!
# A half-dimensional null space and its discriminant

An independent null family occupying half of a diagonal space forces
the signed determinant to be a square. We compute the determinant of
the Gram matrix after adjoining an arbitrary dual family.
-/

namespace Kap15.Subform
open Module QuadraticMap Matrix
variable {K : Type} [Field K] {n k : ℕ}

theorem polar_diag (a x y : Fin n → K) :
    polar (weightedSumSquares K a) x y = 2 * B a x y := by
  simp only [polar, weightedSumSquares_apply, smul_eq_mul, Pi.add_apply, B,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem det_null_block (A : Matrix (Fin k) (Fin k) K) :
    (fromBlocks 0 (1 : Matrix (Fin k) (Fin k) K) 1 A).det = (-1)^k := by
  let L : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K := fromBlocks 1 0 1 1
  have hL : L.det = 1 := by simp [L]
  conv_lhs => rw [← mul_one (fromBlocks _ _ _ _).det, ← hL, ← det_mul]
  unfold L
  rw [fromBlocks_multiply]
  simp only [mul_zero, mul_one, zero_add, det_fromBlocks_one₁₁]
  rw [show A - (1 + A) = -1 by abel, det_neg, det_one, Fintype.card_fin, mul_one]

variable [NeZero (2 : K)]

theorem null_bound {a : Fin n → K} (ha : ∀ i, a i ≠ 0)
    (W : Submodule K (Fin n → K)) (h : ∀ x ∈ W, Q a x = 0) :
    2 * finrank K W ≤ n := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  let q := weightedSumSquares K a
  have hz (x) (hx : x ∈ W) : q x = 0 := by
    simpa only [q, weightedSumSquares_apply, smul_eq_mul, pow_two, Q] using h x hx
  have hle : W ≤ LinearMap.BilinForm.orthogonal q.polarBilin W := by
    intro x hx
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    change q (y+x) - q y - q x = 0
    rw [hz _ (W.add_mem hy hx),hz _ hy,hz _ hx,sub_zero,sub_zero]
  have h' := Submodule.finrank_mono hle
  have hq : LinearMap.BilinForm.Nondegenerate q.polarBilin :=
    nondegenerate_polar_iff.mpr (diagonal_nondegenerate a ha)
  rw [LinearMap.BilinForm.finrank_orthogonal hq,Module.finrank_pi,Fintype.card_fin] at h'
  omega

theorem dual_B {a : Fin n → K} (ha : ∀ i, a i ≠ 0) {u : Fin k → Fin n → K}
    (hi : LinearIndependent K u) :
    ∃ v : Fin k → Fin n → K, ∀ i j, B a (u j) (v i) = if j = i then 1 else 0 := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨v,hv⟩ := CliffordKernel.dual_family (weightedSumSquares K a) u
    (diagonal_nondegenerate a ha) hi
  refine ⟨fun i j => 2*v i j,fun i j => ?_⟩
  rw [Bmul, ← polar_diag,hv]

set_option maxHeartbeats 620000 in
theorem null_discriminant {a : Fin (k+k) → K} (ha : ∀ i, a i ≠ 0)
    {u : Fin k → Fin (k+k) → K} (hi : LinearIndependent K u)
    (ho : ∀ i j, B a (u i) (u j) = 0) : IsSquare ((-1 : K)^k * ∏ i, a i) := by
  obtain ⟨v,hv⟩ := dual_B ha hi
  let e : Fin k ⊕ Fin k ≃ Fin (k+k) := finSumFinEquiv
  let w := Sum.elim u v
  let M := Matrix.of (fun i => w (e.symm i))
  let A := Matrix.of (fun i j => B a (v i) (v j))
  have he : (M * diagonal a * M.transpose).submatrix e e =
      fromBlocks 0 (1 : Matrix (Fin k) (Fin k) K) 1 A := by
    ext i j
    rw [submatrix_apply, mul_apply]
    simp only [mul_diagonal, transpose_apply, M, of_apply, Equiv.symm_apply_apply,
      mul_comm _ (a _)]
    change B a (w i) (w j) = _
    cases i <;> cases j
    · exact ho _ _
    · simp [w,hv,one_apply]
    · rw [Bsym]; simp [w,hv,one_apply,eq_comm]
    · rfl
  have hd := congrArg Matrix.det he
  rw [det_submatrix_equiv_self, det_mul, det_mul, det_diagonal, det_transpose,
    det_null_block] at hd
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨M.det * ∏ i, a i, ?_⟩
  rw [← hd]
  ring

end Kap15.Subform
