import Plane
import DiagonalStep

/-!
# Matrix units in the even Clifford algebra of an isotropic form
-/

namespace Kap15
open CliffordAlgebra EquivEven QuadraticMap
open PfTenKNWittSplitting PfTenKNEvenCliffordBaseChange

theorem no_two_matrix_hom {K A D : Type} [Field K] [Ring A] [Ring D]
    [Algebra K A] [Algebra K D] [Nontrivial D] [NoZeroDivisors D]
    (f : TwoMat A →ₐ[K] D) : False := by
  let x : TwoMat A := Matrix.single 0 1 1
  let y : TwoMat A := Matrix.single 1 0 1
  have hx : x * x = 0 := by simp [x]
  have u : x * y + y * x = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x,y]
  have hx' : f x * f x = 0 := by rw [← map_mul, hx, map_zero]
  have h := (mul_eq_zero.mp hx').elim id id
  apply zero_ne_one (α := D)
  simpa only [map_add, map_mul, map_one, h, mul_zero, zero_mul, add_zero] using congrArg f u

variable {F : Type} [Field F] [Invertible (2 : F)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L1894-L1921 (via LTS Wiki)
-- Credit: @xdaybreakerx
noncomputable def diagonalIsometry {m : ℕ} (a : Fin (m+1) → F) (ha : a 0 ≠ 0) :
    (Q' (Diag (fun i : Fin m => -(a 0)⁻¹ * a i.succ))).IsometryEquiv
      ((-(a 0)⁻¹) • Diag a) := by
  let u := -((a 0)⁻¹)
  have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  have hu0 : u * a 0 = -1 := by rw [show u = -((a 0)⁻¹) from rfl, neg_mul, inv_mul_cancel₀ ha]
  let q := QuadraticMap.weightedSumSquares F (fun i : Fin m => u * a i.succ)
  let r := QuadraticMap.weightedSumSquares F a
  let l := (LinearEquiv.prodComm F (Fin m → F) F).trans
    (Fin.consLinearEquiv F fun _ : Fin (m+1) => F)
  have hmap (t : (Fin m → F) × F) :
      (u • r) (l t) = CliffordAlgebra.EquivEven.Q' q t := by
    rw [CliffordAlgebra.EquivEven.Q'_apply]
    have hl : l t = Fin.cons (α := fun _ : Fin (m+1) => F) t.2 t.1 := rfl
    rw [hl]
    simp only [r, q, smul_apply, QuadraticMap.weightedSumSquares_apply,
      smul_eq_mul, Fin.sum_univ_succ (n := m), Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, ← mul_assoc, hu0, neg_one_mul, Finset.mul_sum]
    have hsum :
        ∑ i : Fin m, u * (a i.succ * (t.1 i * t.1 i)) =
          ∑ i : Fin m, u * a i.succ * (t.1 i * t.1 i) :=
      Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  exact ⟨l, hmap⟩

noncomputable def diagonalPlane {m : ℕ} (a : Fin (m+1) → F) (ha : a 0 ≠ 0) :
    even (addPlane (Diag a)) ≃ₐ[F] TwoMat (even (Diag a)) :=
  planeEquiv (neg_ne_zero.mpr (inv_ne_zero ha)) (diagonalIsometry a ha)

noncomputable def diagonalTwoPlanes {m : ℕ} (a : Fin (m+1) → F) (ha : a 0 ≠ 0) :
    even (addPlane (addPlane (Diag a))) ≃ₐ[F] TwoMat (TwoMat (even (Diag a))) := by
  have h := neg_ne_zero.mpr (inv_ne_zero ha)
  exact (planeEquiv h (addPlaneIso h (diagonalIsometry a ha))).trans (diagonalPlane a ha).mapMatrix

theorem aniso_of_even_map {m : ℕ} {b : Fin (m+3) → F} (hb : ∀ i, b i ≠ 0)
    {D : Type} [Ring D] [Algebra F D] [Nontrivial D] [NoZeroDivisors D]
    (f : even (Diag b) →ₐ[F] D) : Aniso b := by
  by_contra h
  unfold Aniso at h
  push Not at h
  obtain ⟨x, hx, hx0⟩ := h
  obtain ⟨c, hc, ⟨e⟩⟩ := split_diagonal hb ⟨x, hx0, hx⟩
  let g := (evenEquivOfIsometry e).trans (diagonalPlane c (hc 0))
  exact no_two_matrix_hom (f.comp g.symm.toAlgHom)

end Kap15
