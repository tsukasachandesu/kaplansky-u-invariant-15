import Corner

/-!
# Comparing the Clifford index with a matrix algebra acting on it

The images of the diagonal matrix units give disjoint right ideals. This
bounds the number of matrix rows without a classification of simple algebras.
-/

namespace Kap15
open Module
variable {K A B I : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [Fintype I] [DecidableEq I]

theorem matrix_idempotent_ne [Nontrivial B] (f : Matrix I I A →ₐ[K] B) (i : I) :
    f (Matrix.single i i 1) ≠ 0 := by
  intro hi
  have hj : ∀ j : I, f (Matrix.single j j 1) = 0 := by
    intro j
    have h : Matrix.single j j (1 : A) =
        Matrix.single j i 1 * Matrix.single i i 1 * Matrix.single i j 1 := by simp
    rw [h, map_mul, map_mul, hi, mul_zero, zero_mul]
  have h := congrArg f (Matrix.sum_single_one (m := I) (α := A))
  exact zero_ne_one (α := B) (by simpa [map_sum, hj] using h)

theorem matrix_ideal_sum [Module.Finite K B] (f : Matrix I I A →ₐ[K] B) :
    ∑ i : I, idealRank K (f (Matrix.single i i 1)) ≤ finrank K B := by
  let e := fun i : I => f (Matrix.single i i 1)
  let P := fun i => LinearMap.range (LinearMap.mulLeft K (e i))
  let s : (∀ i : I, P i) →ₗ[K] B :=
    { toFun := fun x => ∑ i, (x i).1
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [Finset.smul_sum] }
  have hs : ∀ (i : I) (x : ∀ j, P j), e i * s x = (x i).1 := by
    intro i x
    change e i * (∑ j, (x j).1) = _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · obtain ⟨b, hb⟩ := (x i).2
      change e i * b = _ at hb
      rw [← hb, ← mul_assoc]
      have h : e i * e i = e i := by simp [e, ← map_mul]
      rw [h]
    · intro j _ hji
      obtain ⟨b, hb⟩ := (x j).2
      change e j * b = _ at hb
      rw [← hb, ← mul_assoc]
      have h : e i * e j = 0 := by
        simp [e, ← map_mul, Matrix.single_mul_single_of_ne, Ne.symm hji]
      rw [h, zero_mul]
    · simp
  have hi : Function.Injective s := by
    intro x y h
    funext i
    exact Subtype.ext ((hs i x).symm.trans ((congrArg (e i * ·) h).trans (hs i y)))
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at hle
  exact hle

theorem IndexBound.block_size [Nontrivial B] {h r : ℕ} (hb : IndexBound K h B)
    (hd : finrank K B = 4 ^ r) (f : Matrix I I A →ₐ[K] B) :
    Fintype.card I * 2 ^ (h+r) ≤ 4 ^ r := by
  have := hb.finite
  have hmin (i : I) : 2 ^ (h+r) ≤ idealRank K (f (Matrix.single i i 1)) := by
    have hi := hb.ranks _ (matrix_idempotent_ne f i)
    rw [hd, ← pow_add, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm 2,
      pow_mul] at hi
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hi
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmin i)
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hd]
    using hsum.trans (matrix_ideal_sum f)

theorem IndexBound.at_most_two [Nontrivial B] (hb : IndexBound K 3 B)
    (hd : finrank K B = 256) (f : TwoMat (TwoMat A) →ₐ[K] B) : False := by
  let e := Matrix.compAlgEquiv (Fin 2) (Fin 2) A K
  have hu := hb.block_size (r := 4) hd (f.comp e.symm.toAlgHom)
  norm_num at hu

theorem IndexBound.at_most_one [Nontrivial B] (hb : IndexBound K 2 B)
    (hd : finrank K B = 256) (f : TwoMat (TwoMat (TwoMat A)) →ₐ[K] B) : False := by
  let e := (Matrix.compAlgEquiv (Fin 2) (Fin 2) (TwoMat A) K).trans
    (Matrix.compAlgEquiv (Fin 2 × Fin 2) (Fin 2) A K)
  have hu := hb.block_size (r := 4) hd (f.comp e.symm.toAlgHom)
  norm_num at hu

end Kap15
