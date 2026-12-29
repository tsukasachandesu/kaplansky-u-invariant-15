import Mathlib

/-! # Signed squares and anticommutation of diagonal volume elements

Proof by @xdaybreakerx (OpenMathAgents). Extracted from the supplied Q9class.lean,
retaining the original namespaces, for H4 on Lean 4.33.1.
https://github.com/lefttosolve2/open-math-agents/blob/04d677676a74a0d74fabcbf0aeafd8382e3a85bf/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

namespace PfTenKNCliffordVolume

open CliffordAlgebra QuadraticMap
open scoped TensorProduct

variable {F : Type*} [Field F]

private theorem mul_list_prod_anti {R I : Type*} [Ring R] [Algebra F R]
    (z : I → R) (i : I) (l : List I) (h : ∀ j ∈ l, z i * z j = -(z j * z i)) :
    z i * (l.map z).prod = ((-1 : F) ^ l.length) • ((l.map z).prod * z i) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_assoc, h j List.mem_cons_self, neg_mul, mul_assoc,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), mul_smul_comm, ← mul_assoc,
      pow_succ, mul_comm _ (-1 : F), ← smul_smul, neg_one_smul]

private theorem mul_list_prod_member {R I : Type*} [Ring R] [Algebra F R]
    (z : I → R) (h : ∀ i j, i ≠ j → z i * z j = -(z j * z i))
    (i : I) (l : List I) (hn : l.Nodup) (hi : i ∈ l) :
    z i * (l.map z).prod = ((-1 : F) ^ (l.length - 1)) • ((l.map z).prod * z i) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    rcases List.mem_cons.mp hi with rfl | hi'
    · have ha := mul_list_prod_anti (F := F) z i l (fun k hk => h i k (fun e => hj (e ▸ hk)))
      calc
        z i * (z i * (l.map z).prod) =
            z i * (((-1 : F) ^ l.length) • ((l.map z).prod * z i)) := congrArg (z i * ·) ha
        _ = _ := by rw [mul_smul_comm, mul_assoc]
    · have hij : i ≠ j := fun e => hj (e ▸ hi')
      have hlen : l.length - 1 + 1 = l.length := by
        have hp : 0 < l.length := List.length_pos_of_mem hi'
        omega
      have hsign : (-1 : F) ^ l.length = (-1) ^ (l.length - 1) * (-1) := by
        calc
          _ = (-1 : F) ^ (l.length - 1 + 1) := congrArg _ hlen.symm
          _ = _ := pow_succ _ _
      rw [← mul_assoc, h i j hij, neg_mul, mul_assoc, ih hl hi', mul_smul_comm, ← mul_assoc,
        hsign, mul_comm _ (-1 : F), ← smul_smul, neg_one_smul]

private def signedProduct : List F → F
  | [] => 1
  | a :: l => (-1) ^ l.length * a * signedProduct l

private theorem list_volume_sq {R I : Type*} [Ring R] [Algebra F R]
    (a : I → F) (z : I → R)
    (hs : ∀ i, z i * z i = algebraMap F R (a i))
    (h : ∀ i j, i ≠ j → z i * z j = -(z j * z i))
    (l : List I) (hn : l.Nodup) :
    (l.map z).prod * (l.map z).prod = algebraMap F R (signedProduct (l.map a)) := by
  induction l with
  | nil => simp [signedProduct]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.prod_cons, signedProduct, List.length_map]
    have hc := mul_list_prod_anti (F := F) z j l (fun k hk => h j k (fun e => hj (e ▸ hk)))
    let p := (l.map z).prod
    change (z j * p) * (z j * p) = _
    calc
      _ = ((z j * p) * z j) * p := by simp only [mul_assoc]
      _ = ((-1 : F) ^ l.length) • ((p * (z j * z j)) * p) := by
        rw [hc, smul_mul_assoc, smul_mul_assoc, mul_assoc p]
      _ = _ := by
        rw [hs, ← Algebra.commutes (a j) p, mul_assoc, ih hl, ← map_mul,
          Algebra.smul_def, ← map_mul, ← mul_assoc]

private theorem signedProduct_even (n : ℕ) (l : List F) (hl : l.length = 2 * n) :
    signedProduct l = (-1) ^ n * l.prod := by
  induction n generalizing l with
  | zero =>
    have h0 : l = [] := by simpa using hl
    simp [h0, signedProduct]
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      cases l with
      | nil => simp at hl; omega
      | cons b l =>
        have htail : l.length = 2 * n := by simp only [List.length_cons] at hl; omega
        have he : (-1 : F) ^ l.length = 1 := (show Even l.length by exact ⟨n, by omega⟩).neg_one_pow
        simp only [signedProduct, List.length_cons, List.prod_cons, pow_succ (-1 : F) l.length,
          he, ih l htail, one_mul, pow_succ (-1 : F) n]
        ring

variable {I : Type*} [Fintype I] [DecidableEq I]

private def coord (a : I → F) (i : I) : CliffordAlgebra (weightedSumSquares F a) :=
  ι (weightedSumSquares F a) (Pi.single i 1)

private theorem coord_sq (a : I → F) (i : I) :
    coord a i * coord a i = algebraMap F _ (a i) := by
  rw [coord, ι_sq_scalar]
  simp [weightedSumSquares_apply, Pi.single_apply]

private theorem coord_anti (a : I → F) (i j : I) (hij : i ≠ j) :
    coord a i * coord a j = -(coord a j * coord a i) := by
  apply ι_mul_ι_comm_of_isOrtho
  rw [← isOrtho_polarBilin]
  change polar (weightedSumSquares F a) (Pi.single i 1) (Pi.single j 1) = 0
  simp only [polar, weightedSumSquares_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hi : k = i
  · subst k
    simp [hij]
  · by_cases hj : k = j
    · subst k
      simp [hi]
    · simp [hi, hj]

/-- Product of the diagonal coordinate generators in the Clifford algebra. -/
noncomputable def diagonalVolume (a : I → F) : CliffordAlgebra (weightedSumSquares F a) :=
  (Finset.univ.toList.map (coord a)).prod

/-- In dimension 2n, the square of the volume element is the signed determinant. -/
theorem diagonalVolume_sq (a : I → F) (n : ℕ) (hn : Fintype.card I = 2 * n) :
    diagonalVolume a * diagonalVolume a =
      algebraMap F _ ((-1) ^ n * ∏ i, a i) := by
  classical
  let l := (Finset.univ : Finset I).toList
  have hl : (l.map a).length = 2 * n := by simpa [l] using hn
  have hp : (l.map a).prod = ∏ i, a i := by simp [l]
  change (l.map (coord a)).prod * (l.map (coord a)).prod = _
  rw [list_volume_sq a (coord a) (coord_sq a) (coord_anti a) l (Finset.nodup_toList _),
    signedProduct_even n (l.map a) hl, hp]

/-- In even dimension the volume element anticommutes with every vector generator. -/
theorem diagonalVolume_anti (a : I → F) (n : ℕ) (hn : Fintype.card I = 2 * n) (x : I → F) :
    ι (weightedSumSquares F a) x * diagonalVolume a +
      diagonalVolume a * ι (weightedSumSquares F a) x = 0 := by
  classical
  let l := (Finset.univ : Finset I).toList
  have hcoord (i : I) : coord a i * diagonalVolume a + diagonalVolume a * coord a i = 0 := by
    have hi : i ∈ l := by simp [l]
    have hlen : l.length = 2 * n := by simpa [l] using hn
    have hp : 0 < l.length := List.length_pos_of_mem hi
    have ho : Odd (l.length - 1) := ⟨n - 1, by omega⟩
    change coord a i * (l.map (coord a)).prod + (l.map (coord a)).prod * coord a i = 0
    rw [mul_list_prod_member (F := F) (coord a) (coord_anti a) i l (Finset.nodup_toList _) hi,
      ho.neg_one_pow, neg_one_smul, neg_add_cancel]
  have hx : ∑ i : I, x i • Pi.single i (1 : F) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hι : ι (weightedSumSquares F a) x = ∑ i : I, x i • coord a i := by
    calc
      _ = ι (weightedSumSquares F a) (∑ i : I, x i • Pi.single i 1) := congrArg _ hx.symm
      _ = _ := by simp only [map_sum, LinearMap.map_smul, coord]
  rw [hι, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_zero]
  intro i _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hcoord, smul_zero]

end PfTenKNCliffordVolume

#check PfTenKNCliffordVolume.diagonalVolume_sq
#check PfTenKNCliffordVolume.diagonalVolume_anti
#print axioms PfTenKNCliffordVolume.diagonalVolume_sq
#print axioms PfTenKNCliffordVolume.diagonalVolume_anti
