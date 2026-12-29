import Component
import Albert

/-!
# Extracting two commuting quaternion pairs from a Clifford frame
-/

namespace Kap15.Six
open CliffordAlgebra
open scoped TensorProduct

variable {F A : Type} [Field F] [Ring A] [Algebra F A]

abbrev H (a b : F) := QuaternionAlgebra F a 0 b
abbrev Product (a b c d : F) := H a b ⊗[F] H (-(a*b)*c) (-(a*b)*d)

def hBasis {a b : F} (x y : A) (hx : x*x = algebraMap F A a)
    (hy : y*y = algebraMap F A b) (h : x*y = -(y*x)) :
    QuaternionAlgebra.Basis (R := F) A a 0 b where
  i := x
  j := y
  k := x*y
  i_mul_i := by simp [hx, Algebra.algebraMap_eq_smul_one]
  j_mul_j := by simp [hy, Algebra.algebraMap_eq_smul_one]
  i_mul_j := rfl
  j_mul_i := by simp [h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean#L4436-L4443 (via LTS Wiki)
-- Credit: @xdaybreakerx
theorem commLift {a b : F} (B : QuaternionAlgebra.Basis (R := F) A a 0 b) (x : A)
    (hi : Commute x B.i) (hj : Commute x B.j) (y : H a b) : Commute x (B.liftHom y) := by
  change Commute x (algebraMap F A y.re + y.imI • B.i + y.imJ • B.j + y.imK • B.k)
  have hk : Commute x B.k := B.i_mul_j ▸ hi.mul_right hj
  have hscalar : Commute x (algebraMap F A y.re) := (Algebra.commutes y.re x).symm
  exact ((hscalar.add_right (hi.smul_right _)).add_right
    (hj.smul_right _)).add_right (hk.smul_right _)

theorem twoswap {x y z : A} (hx : x*z = -(z*x)) (hy : y*z = -(z*y)) :
    Commute (x*y) z := by
  show x*y*z = z*(x*y)
  rw [mul_assoc, hy, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc]

theorem partCommute {x y z : A} (h : x*y = -(y*x))
    (hx : x*z = -(z*x)) (hy : y*z = -(z*y)) :
    Commute x (x*y*z) ∧ Commute y (x*y*z) := by
  have h₁ : Commute x (y*z) :=
    (twoswap (x := y) (y := z) (z := x) (by rw [h, neg_neg]) (by rw [hx, neg_neg])).symm
  have h₂ : Commute y (x*z) :=
    (twoswap (x := x) (y := z) (z := y) h (by rw [hy, neg_neg])).symm
  constructor
  · rw [mul_assoc]
    exact (Commute.refl x).mul_right h₁
  · rw [h, neg_mul, mul_assoc]
    exact ((Commute.refl y).mul_right h₂).neg_right

theorem product_sq {x y : A} {a b : F} (hx : x*x = algebraMap F A a)
    (hy : y*y = algebraMap F A b) (h : x*y = -(y*x)) :
    x*y*(x*y) = algebraMap F A (-(a*b)) := by
  have h' : y*x = -(x*y) := by rw [h, neg_neg]
  rw [← mul_assoc, mul_assoc x y x, h', mul_neg, neg_mul, ← mul_assoc, hx, mul_assoc,
    hy, map_neg, map_mul]

theorem commute_sq {x y : A} {a b : F} (hx : x*x = algebraMap F A a)
    (hy : y*y = algebraMap F A b) (h : Commute x y) :
    x*y*(x*y) = algebraMap F A (a*b) := by
  rw [← mul_assoc, mul_assoc x y x, h.symm.eq, ← mul_assoc, hx, mul_assoc, hy, map_mul]

theorem combine_anti {p z w : A} (hp : Commute p z) (hq : Commute p w)
    (h : z*w = -(w*z)) : p*z*(p*w) = -(p*w*(p*z)) := by
  rw [← mul_assoc, mul_assoc p z p, hp.symm.eq, ← mul_assoc,
    mul_assoc (p*p), h, mul_neg, ← mul_assoc (p*w) p z, mul_assoc p w p, hq.symm.eq,
    ← mul_assoc, mul_assoc (p*p)]
  simp only [mul_assoc]

def products {a b c d : F} {x y z w : A}
    (hx : x*x = algebraMap F A a) (hy : y*y = algebraMap F A b)
    (hz : z*z = algebraMap F A c) (hw : w*w = algebraMap F A d)
    (hxy : x*y = -(y*x)) (hxz : x*z = -(z*x)) (hxw : x*w = -(w*x))
    (hyz : y*z = -(z*y)) (hyw : y*w = -(w*y)) (hzw : z*w = -(w*z)) :
    Product a b c d →ₐ[F] A := by
  let B := hBasis x y hx hy hxy
  have hp := product_sq hx hy hxy
  have h₁ := twoswap hxz hyz
  have h₂ := twoswap hxw hyw
  let C := hBasis (x*y*z) (x*y*w) (commute_sq hp hz h₁) (commute_sq hp hw h₂)
    (combine_anti h₁ h₂ hzw)
  have hz' := partCommute hxy hxz hyz
  have hw' := partCommute hxy hxw hyw
  exact Algebra.TensorProduct.lift B.liftHom C.liftHom fun u v =>
    (commLift B _ (commLift C x hz'.1 hw'.1 v).symm
      (commLift C y hz'.2 hw'.2 v).symm u).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R3.H3.R1.H2.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
private lemma clifford_iota_anticomm {K : Type*} [Field K] {d : ℕ} (a : Fin d → K)
    {i j : Fin d} (hij : i ≠ j) :
    CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K a) (Pi.single i 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K a) (Pi.single j 1) =
    - (CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K a) (Pi.single j 1) *
      CliffordAlgebra.ι (QuadraticMap.weightedSumSquares K a) (Pi.single i 1)) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := QuadraticMap.weightedSumSquares K a)
    (Pi.single i 1) (Pi.single j 1)
  have hpol : QuadraticMap.polar (QuadraticMap.weightedSumSquares K a)
      (Pi.single i 1) (Pi.single j 1) = 0 := by
    simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  rw [hpol, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma weightedSumSquares_single {K : Type*} [CommRing K] {d : ℕ} (a : Fin d → K) (i : Fin d) :
    QuadraticMap.weightedSumSquares K a (Pi.single i 1) = a i := by
  rw [QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h


noncomputable def product_map (w : Fin 5 → F) :
    Product (w 0) (w 1) (w 2) (w 3) →ₐ[F] CliffordAlgebra (Diag w) := by
  let g := fun i => ι (Diag w) (Pi.single i 1)
  have hs : ∀ i, g i * g i = algebraMap F _ (w i) := by
    intro i
    unfold g
    rw [CliffordAlgebra.ι_sq_scalar, weightedSumSquares_single]
  have ha := fun {i j : Fin 5} (h : i ≠ j) => clifford_iota_anticomm w h
  exact products (hs 0) (hs 1) (hs 2) (hs 3) (ha (by decide)) (ha (by decide))
    (ha (by decide)) (ha (by decide)) (ha (by decide)) (ha (by decide))

end Kap15.Six
