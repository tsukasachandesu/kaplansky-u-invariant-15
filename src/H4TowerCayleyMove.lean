import H4TowerCayleyAvoid
import DiagonalStep

/-! # 任意の非退化対角形式の一般 Cayley 変換

Google DeepMind の SkewCayley.dotProduct_mulVec_eq_zero_of_skew の計算を
標数 2 以外の体に移す。正定値性は用いず、行列式を零行列で特殊化する。
https://github.com/google-deepmind/formal-papers-2026/blob/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2602.10689/Papers/arxiv_2602_10689/SkewCayley.lean
-/
noncomputable section
namespace H4.Tower.Cayley
open Kap15.Line Cardinal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

variable {F E L : Type} [Field F] [Field E] [Field L] {n d r : ℕ}

open Matrix MvPolynomial
variable {a x y : Fin n → L} {t : Vars n → L}

def skew {R : Type} [CommRing R] (u : Vars n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => u (i,j) - u (j,i)

theorem skew_dot [NeZero (2 : L)] (C : Matrix (Fin n) (Fin n) L)
    (hC : Cᵀ = -C) (v : Fin n → L) : v ⬝ᵥ (C *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (C *ᵥ v) = -(v ⬝ᵥ (C *ᵥ v)) :=
    calc
      v ⬝ᵥ (C *ᵥ v) = (v ᵥ* C) ⬝ᵥ v := Matrix.dotProduct_mulVec v C v
      _ = (Cᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = ((-C) *ᵥ v) ⬝ᵥ v := by rw [hC]
      _ = -(v ⬝ᵥ (C *ᵥ v)) := by rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  apply mul_left_cancel₀ (NeZero.ne (2 : L))
  rw [mul_zero,two_mul]
  exact eq_neg_iff_add_eq_zero.mp h

theorem Equation.isometry [NeZero (2 : L)] (h : Equation a t x y) :
    Kap15.Diag a y = Kap15.Diag a x := by
  have hz := skew_dot (skew t) (by ext i j; simp [skew]) (x + y)
  have eq : skew t *ᵥ (x + y) = fun i => a i * (x i - y i) := funext h
  rw [eq,dotProduct] at hz
  apply sub_eq_zero.mp
  simp only [Kap15.Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,← Finset.sum_sub_distrib]
  rw [← neg_zero,← hz, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  ring

theorem shifted_unit [Algebra F L] {c : Fin n → F} (hc : ∀ i, c i ≠ 0)
    (ht : AlgebraicIndependent F t) :
    IsUnit (Matrix.det (Matrix.diagonal ((algebraMap F L) ∘ c) + skew t)) := by
  let P : Matrix (Fin n) (Fin n) (MvPolynomial (Vars n) F) :=
    Matrix.diagonal (MvPolynomial.C ∘ c) + skew X
  have ev : (aeval t).mapMatrix P = Matrix.diagonal ((algebraMap F L) ∘ c) + skew t := by
    ext i j
    by_cases e : i = j <;>
      simp [P, AlgHom.mapMatrix_apply, skew,e]
  have at0 : (aeval (R := F) (fun _ : Vars n => (0 : F))).mapMatrix P =
      Matrix.diagonal c := by
    ext i j
    by_cases e : i = j <;>
      simp [P, AlgHom.mapMatrix_apply, skew,e]
  rw [← ev,← AlgHom.map_det, isUnit_iff_ne_zero]
  intro h
  have he : P.det = 0 := ht (h.trans (map_zero _).symm)
  have z := congrArg (aeval (R := F) (fun _ : Vars n => (0 : F))) he
  rw [AlgHom.map_det,at0,Matrix.det_diagonal,map_zero] at z
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)) z

def move (a : Fin n → L) (t : Vars n → L) : Module.End L (Fin n → L) :=
  ((Matrix.diagonal a + skew t)⁻¹).mulVecLin.comp (Matrix.diagonal a - skew t).mulVecLin

theorem equation (h : IsUnit (Matrix.det (Matrix.diagonal a + skew t))) (x : Fin n → L) :
    Equation a t x (move a t x) := by
  have e : (Matrix.diagonal a + skew t) *ᵥ (move a t x) =
      (Matrix.diagonal a - skew t) *ᵥ x := by
    rw [move, LinearMap.comp_apply, mulVecLin_apply,mulVecLin_apply, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ h, one_mulVec]
  rw [add_mulVec, sub_mulVec] at e
  intro i
  change (skew t *ᵥ (x + move a t x)) i = _
  rw [mulVec_add,Pi.add_apply]
  have l := congrFun e i
  simp only [Pi.add_apply,Pi.sub_apply,mulVec_diagonal] at l
  linear_combination l

#print axioms Equation.isometry
#print axioms shifted_unit
#print axioms equation
end H4.Tower.Cayley
end
