import Rank

/-!
# Removing matrix factors without invoking uniqueness of a Brauer presentation
-/

namespace Kap15
open Module

def RankBound (K : Type) [Field K] (h : ℕ) (A : Type) [Ring A] [Algebra K A] : Prop :=
  ∀ x : A, x ≠ 0 → 4 ^ h * finrank K A ≤ idealRank K x ^ 2

variable {K : Type} [Field K] {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    {h : ℕ}

theorem IndexBound.finite (hb : IndexBound K h A) : Module.Finite K A := by
  induction hb with
  | division _ _ => infer_instance
  | matrix _ ih => infer_instance
  | equiv e _ ih =>
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

theorem RankBound.transport [Module.Finite K B] (ha : RankBound K h A) (e : A ≃ₐ[K] B) :
    RankBound K h B := by
  intro x hx
  have he : idealRank K (e.symm x) ≤ idealRank K x := by
    apply finrank_factor _ _ e.symm.toLinearMap e.toLinearMap
    intro y
    simp
  rw [← e.toLinearEquiv.finrank_eq]
  exact (ha _ (fun hz => hx (e.symm.injective (hz.trans (map_zero _).symm)))).trans
    (Nat.pow_le_pow_left he 2)

theorem RankBound.block [Module.Finite K A] (ha : RankBound K h A) :
    RankBound K h (TwoMat A) := by
  intro M hM
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! he
    exact hM (Matrix.ext fun i j => he i j)
  have hi := ha (M i j) hij
  have hr := Nat.pow_le_pow_left (entry_le_rank K M i j) 2
  rw [Module.finrank_matrix, Fintype.card_fin]
  nlinarith only [hi, hr]

theorem RankBound.corner [Module.Finite K A] (hm : RankBound K h (TwoMat A)) :
    RankBound K h A := by
  intro x hx
  have xn : (Matrix.single (0 : Fin 2) (0 : Fin 2) x) ≠ 0 := by
    intro he
    exact hx (by simpa using congrArg (fun M : TwoMat A => M 0 0) he)
  have hh := (hm _ xn).trans (Nat.pow_le_pow_left (rank_single_le K x) 2)
  rw [Module.finrank_matrix, Fintype.card_fin] at hh
  nlinarith only [hh]

theorem IndexBound.ranks (hb : IndexBound K h A) : RankBound K h A := by
  induction hb with
  | @division D _ _ _ _ _ r hr dim =>
    intro x hx
    have hin : Function.Injective (LinearMap.mulLeft K x) := by
      intro y z hy
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show x * (y-z) = 0 by
        rw [mul_sub]; exact sub_eq_zero.mpr hy)).resolve_left hx
    rw [idealRank, LinearMap.finrank_range_of_inj hin, dim, sq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr)
  | matrix hb ih =>
    have := hb.finite
    exact ih.block
  | equiv e hb ih =>
    have := hb.finite
    have := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
    exact ih.transport e.symm

theorem RankBound.domain [Module.Finite K A] (ha : RankBound K h A)
    (hd : finrank K A = 4 ^ h) : NoZeroDivisors A := by
  constructor
  intro x y hz
  by_cases hx : x = 0
  · exact .inl hx
  right
  have hl := ha x hx
  rw [← hd] at hl
  have hu : idealRank K x ≤ finrank K A := (LinearMap.mulLeft K x).finrank_range_le
  have he : idealRank K x = finrank K A := by nlinarith
  have hf : Function.Injective (LinearMap.mulLeft K x) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq he
  exact hf (hz.trans (map_zero _).symm)

theorem division_after_three_planes [Module.Finite K B] (hb : IndexBound K 4 A)
    (e : A ≃ₐ[K] TwoMat (TwoMat (TwoMat B))) (hd : finrank K B = 256) :
    NoZeroDivisors B :=
  (hb.ranks.transport e).corner.corner.corner.domain hd

end Kap15
