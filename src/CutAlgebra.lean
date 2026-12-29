import CutRelation
import CurvePowers

/-!
# From a relation with nonzero normal value to generation on a hyperplane

The extra factor a in the remainder keeps the degree-zero case uniform.
-/

namespace Kap15.Hilbert.Cut
open Submodule
open scoped Pointwise
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {V J : Submodule F L} {a : L} {b : F} {m n k : ℕ}
variable {x y : L} {u v : F}

structure Cong (V J : Submodule F L) (a : L) (b : F) (n : ℕ) (x : L) (u : F) : Prop where
  mem : x ∈ V^n
  rem : a * (algebraMap F L (b^n) * x - algebraMap F L u * a^n) ∈ V^n * J

theorem Cong.mul (hx : Cong V J a b m x u) (hy : Cong V J a b n y v) (ha : a ∈ V) :
    Cong V J a b (m+n) (x*y) (u*v) := by
  refine ⟨Curve.pow_product hx.mem hy.mem,?_⟩
  let f := algebraMap F L
  have m₁ : f (b^n)*y ∈ V^n := by rw [←Algebra.smul_def];exact smul_mem _ _ hy.mem
  have m₂ : f u*a^m ∈ V^m := by rw [←Algebra.smul_def];exact smul_mem _ _ (V.pow_mem_pow ha _)
  have h₁ := mul_mem_mul hx.rem m₁
  have h₂ := mul_mem_mul m₂ hy.rem
  rw [mul_right_comm] at h₁
  rw [←mul_assoc] at h₂
  rw [pow_add,pow_add,pow_add]
  convert add_mem h₁ h₂ using 1
  unfold f
  rw [map_mul,map_mul]
  ring

theorem Cong.pow (hx : Cong V J a b 1 x u) (ha : a ∈ V) (n : ℕ) :
    Cong V J a b n (x^n) (u^n) := by
  induction n with
  | zero => exact ⟨by simp,by simp⟩
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul hx ha

theorem Cong.part (hx : Cong V J a b 1 x u) (hy : Cong V J a b 1 y v) (ha : a ∈ V)
    (i : Fin (k+1)) : Cong V J a b k (Cut.part x y i) (Cut.part u v i) := by
  have h := (hy.pow ha i.val).mul (hx.pow ha (k-i.val)) ha
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)] at h
  exact h

theorem Cong.term {p : Fin 4 → L} {q : Fin 4 → F}
    (h : ∀ i, Cong V J a b 1 (p i) (q i)) (ha : a ∈ V) (i : Box k) :
    Cong V J a b (order k) (Cut.term p i) (Cut.term q i) :=
  ((h 0).part (h 1) ha i.1).mul
    (((h 0).part (h 2) ha i.2.1).mul ((h 0).part (h 3) ha i.2.2) ha) ha

theorem power_mem {p : Box k → F} {s : Fin 4 → L} {t : Fin 4 → F}
    (h : ∀ i, Cong V J a b 1 (s i) (t i)) (ha : a ∈ V)
    (he : ∑ i, p i • term s i = 0) (hn : (∑ i, p i * term t i) ≠ 0) :
    a^(order k+1) ∈ V^order k * J := by
  let f := algebraMap F L
  let z := ∑ i, p i * term t i
  let r := order k
  have hsum : ∑ i, p i • (a * (f (b^r) * term s i - f (term t i) * a^r)) ∈ V^r * J :=
    sum_mem fun i _ => smul_mem _ _ (Cong.term h ha i).rem
  have h₁ : (-z) • a^(r+1) ∈ V^r * J := by
    convert hsum using 1
    have hh : (∑ i, f (p i) * term s i) = 0 := by
      simpa only [Algebra.smul_def] using he
    calc
      _ = a * (f (b^r) * (∑ i, f (p i) * term s i) - f z * a^r) := by
        rw [hh,mul_zero,zero_sub,Algebra.smul_def,map_neg,pow_succ]
        ring
      _ = _ := by
        simp only [z,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,
          Algebra.smul_def]
        exact Finset.sum_congr rfl fun _ _ => by unfold f;ring
  have h₀ : -z ≠ 0 := neg_ne_zero.mpr hn
  simpa only [inv_smul_smul₀ h₀] using smul_mem (V^r * J) (-z)⁻¹ h₁

end Kap15.Hilbert.Cut
