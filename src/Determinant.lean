import WeakTowers

/-!
# Discriminants after removing two hyperbolic planes
-/

namespace Kap15
open QuadraticMap

variable {F : Type} [Field F] [Invertible (2 : F)] {n : ℕ}

theorem diag_matrix (a : Fin n → F) :
    QuadraticForm.toMatrix' (Diag a) = Matrix.diagonal a := by
  ext i j
  rw [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply]
  by_cases hij : i = j
  · subst j
    rw [associated_eq_self_apply, Matrix.diagonal_apply_eq]
    simp [Diag, weightedSumSquares_apply, Pi.single_apply]
  rw [Matrix.diagonal_apply_ne _ hij]
  rw [associated_isOrtho, isOrtho_def]
  simp only [Diag, weightedSumSquares_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k = i
  · subst k
    simp [Pi.single_eq_of_ne hij]
  · simp [Pi.single_eq_of_ne h]

theorem diag_discr (a : Fin n → F) :
    QuadraticForm.discr' (Diag a) = ∏ i, a i := by
  rw [QuadraticForm.discr', diag_matrix, Matrix.det_diagonal]

theorem product_isometry {a b : Fin n → F} (e : (Diag a).IsometryEquiv (Diag b)) :
    ∃ z, (∏ i, a i) = z * z * ∏ i, b i := by
  let l := e.toLinearEquiv.toLinearMap
  have h : Diag a = (Diag b).comp l := by
    ext x
    exact (e.map_app x).symm
  refine ⟨l.toMatrix'.det, ?_⟩
  rw [← diag_discr a, h, QuadraticForm.discr'_comp, diag_discr b]

def prefixPlane (a : Fin n → F) : Fin (n+2) → F :=
  Fin.cons 1 (Fin.cons (-1) a)

theorem pair_product (a : Fin n → F) :
    ∏ i, prefixPlane a i = -(∏ i, a i) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [prefixPlane]

def pairCoordinates : (Fin (n+2) → F) ≃ₗ[F] (Fin n → F) × (F × F) where
  toFun x := (fun i => x i.succ.succ, x 0 + x 1, x 0 - x 1)
  invFun t := Fin.cons ((t.2.1 + t.2.2)/2) (Fin.cons ((t.2.1 - t.2.2)/2) t.1)
  left_inv x := by
    have h2 := Invertible.ne_zero (2 : F)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      field_simp
      <;> ring
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.succ_zero_eq_one, Fin.cons_one, Fin.cons_zero]
        field_simp
        <;> ring
      · simp
  right_inv t := by
    have h2 := Invertible.ne_zero (2 : F)
    apply Prod.ext
    · funext i; simp
    · apply Prod.ext <;> simp [Fin.cons_one] <;> field_simp <;> ring
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp <;> ring
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp [mul_add, mul_sub]

def pairIso (a : Fin n → F) :
    (Diag (prefixPlane a)).IsometryEquiv (addPlane (Diag a)) := by
  refine ⟨pairCoordinates, ?_⟩
  intro x
  change (Diag a) (fun i => x i.succ.succ) + (x 0+x 1)*(x 0-x 1) =
    (Diag (prefixPlane a)) x
  simp only [Diag, weightedSumSquares_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ (n := n+1), Fin.sum_univ_succ (n := n)]
  simp [prefixPlane]
  <;> ring

theorem signed_residual {a : Fin (n+5) → F} {d : Fin (n+1) → F}
    (he : Nine.SplitsTwo a d) (ha : IsSquare (-(∏ i, a i))) :
    IsSquare (-(∏ i, d i)) := by
  obtain ⟨e⟩ := he
  let i := (pairIso (prefixPlane d)).trans
    ((pairIso d).prod (QuadraticMap.IsometryEquiv.refl _))
  obtain ⟨z, hz⟩ := product_isometry (i.trans e.symm)
  rw [pair_product, pair_product, neg_neg] at hz
  rw [hz, ← mul_neg]
  exact (IsSquare.mul_self z).mul ha

end Kap15
