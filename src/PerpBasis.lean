import DiagonalStep

/-! Diagonal coordinates on the orthogonal complement of a non-isotropic vector. -/
namespace Kap15
open QuadraticMap Module Submodule
open scoped Pointwise

variable {K : Type} [Field K] [CharZero K]

theorem perp_basis {b v : Fin 15 → K} (hb : ∀ i, b i ≠ 0)
    (hv : (∑ i, b i * v i ^ 2) ≠ 0) :
    ∃ (c : Fin 14 → K) (w : Fin 14 → Fin 15 → K), (∀ i, c i ≠ 0) ∧
    (∀ j, ∑ i, b i * v i * w j i = 0) ∧
    ∀ j k, ∑ i, b i * w j i * w k i = if j = k then c j else 0 := by
  letI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let B : LinearMap.BilinForm K (Fin 15 → K) := (Diag b).polarBilin
  have he (x y : Fin 15 → K) : B x y = 2 * ∑ i, b i * x i * y i := by
    simp only [B,Diag,polarBilin_apply_apply,polar,weightedSumSquares_apply,smul_eq_mul,
      Pi.add_apply, ← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hvv : B v v ≠ 0 := by
    rw [he]
    apply mul_ne_zero two_ne_zero
    simpa only [pow_two, mul_assoc] using hv
  have hv0 : v ≠ 0 := by
    intro e
    rw [e] at hvv
    exact hvv (map_zero _)
  have hn : B.Nondegenerate := nondegenerate_polar_iff.mpr (diagonal_nondegenerate b hb)
  have hr : B.IsRefl := fun x y => (polar_comm (Diag b) y x).trans
  let W := LinearMap.BilinForm.orthogonal B (K ∙ v)
  have hd : finrank K W = 14 := by
    unfold W
    rw [LinearMap.BilinForm.finrank_orthogonal hn,finrank_span_singleton hv0]
    simp
  let R : LinearMap.BilinForm K W := LinearMap.BilinForm.restrict B W
  have hs : LinearMap.IsSymm R := ⟨fun x y => polar_comm (Diag b) x.val y.val⟩
  have hn' : R.Nondegenerate :=
    LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B hn hr hvv
  have hex := LinearMap.BilinForm.exists_orthogonal_basis (B := R) hs
  rw [hd] at hex
  obtain ⟨u,hu⟩ := hex
  have hu' := hu.not_isOrtho_basis_self_of_separatingLeft hn'.1
  let w : Fin 14 → Fin 15 → K := fun i => u i
  let c := fun j => ∑ i, b i * w j i * w j i
  refine ⟨c,w,?_,?_,?_⟩
  · intro j hj
    apply hu' j
    change B (w j) (w j) = 0
    rw [he,show (∑ i, b i * w j i * w j i) = 0 from hj,mul_zero]
  · intro j
    have h : B v (w j) = 0 := (u j).property v (mem_span_singleton_self v)
    rw [he] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  · intro j k
    split
    · subst k
      rfl
    · rename_i hjk
      have h : B (w j) (w k) = 0 := hu hjk
      rw [he] at h
      exact (mul_eq_zero.mp h).resolve_left two_ne_zero

end Kap15
