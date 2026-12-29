import IndexTower

/-!
# The discriminant detected by an anticommuting family

The product of the fifteen generators is central in an algebra of dimension
2^14. To see this, the centralizer already contains fourteen generators, so
the dimension estimate for an even anticommuting family applies to it.
-/

namespace Kap15.Volume
open Index

variable {K A I : Type} [Field K] [Ring A] [Algebra K A]

theorem move_letter [DecidableEq I] (g : I → A)
    (anti : ∀ i j, i ≠ j → g i * g j = -(g j * g i)) (i : I)
    (l : List I) :
    (l.map g).prod * g i =
      (-1 : A) ^ l.countP (fun j => decide (j ≠ i)) * (g i * (l.map g).prod) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, List.countP_cons]
    have central : Commute (g j) ((-1 : A) ^ l.countP (fun k => decide (k ≠ i))) :=
      (Commute.one_right (g j)).neg_right.pow_right _
    rw [← mul_assoc, central.eq, mul_assoc, ← mul_assoc (g j)]
    by_cases e : j = i
    · simp [e, mul_assoc]
    · rw [anti j i e]
      simp [e, pow_succ, mul_assoc]

theorem volume_sq [DecidableEq I] (g : I → A) (w : I → K)
    (sq : ∀ i, g i * g i = algebraMap K A (w i))
    (anti : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (l : List I) (hl : l.Nodup) :
    (l.map g).prod * (l.map g).prod =
      algebraMap K A ((-1 : K) ^ (l.length.choose 2) * (l.map w).prod) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
    have count : l.countP (fun j => decide (j ≠ i)) = l.length := by
      rw [List.countP_eq_length_filter]
      exact congrArg List.length (List.filter_eq_self.mpr fun j hj => by
        simp only [decide_eq_true_eq]
        exact fun he => hi (he ▸ hj))
    have move := move_letter g anti i l
    rw [count] at move
    have cc : Commute (g i) ((-1 : A) ^ l.length) :=
      (Commute.one_right (g i)).neg_right.pow_right _
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons,
      Nat.choose_succ_succ, Nat.choose_one_right, pow_add, ← mul_assoc, mul_assoc (g i),
      move, ← mul_assoc, cc.eq, mul_assoc, mul_assoc, mul_assoc (g i),
      ← mul_assoc (g i) (g i), sq i]
    rw [ih hn]
    rw [← map_one (algebraMap K A), ← map_neg, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    ring

theorem central_of_full_frame [NeZero (2 : K)] [Nontrivial A] [FiniteDimensional K A]
    (hA : Module.finrank K A = 2 ^ 14) (w : Fin 15 → K) (nw : ∀ i, w i ≠ 0)
    (g : Fin 15 → A) (sq : ∀ i, g i * g i = algebraMap K A (w i))
    (anti : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (z : A) (hz : ∀ i, z * g i = g i * z) : ∀ y, z * y = y * z := by
  let B := Subalgebra.centralizer K ({z} : Set A)
  have mem (i : Fin 15) : g i ∈ B := by
    rw [show B = Subalgebra.centralizer K ({z} : Set A) from rfl,
      Subalgebra.mem_centralizer_iff]
    rintro y (rfl : y = z)
    exact hz i
  have bound : 2 ^ 14 ≤ Module.finrank K B := by
    by_contra! small
    apply no_frame_below_pow (K := K) (A := B) (I := Fin 14)
      (by decide) (by simpa using small) (fun i => w i.succ) (fun i => nw _)
    refine ⟨fun i => ⟨g i.succ, mem _⟩, ?_, ?_⟩
    · intro i
      rw [pow_two]
      exact Subtype.ext (sq _)
    · intro i j hij
      exact Subtype.ext (anti _ _ (fun h => hij (Fin.succ_injective _ h)))
  have top : B.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm B.toSubmodule.finrank_le (hA ▸ bound))
  intro y
  have hy : y ∈ B.toSubmodule := by rw [top]; exact Submodule.mem_top
  exact (Subalgebra.mem_centralizer_iff K).mp (show y ∈ B from hy) z (Set.mem_singleton z)

theorem frame_discriminant [NeZero (2 : K)] [Nontrivial A] [FiniteDimensional K A]
    (hA : Module.finrank K A = 2 ^ 14)
    (hc : ∀ x : A, (∀ y, x * y = y * x) → ∃ r : K, x = algebraMap K A r)
    {w : Fin 15 → K} (nw : ∀ i, w i ≠ 0) (hf : Frame (A := A) w) :
    IsSquare (-(∏ i, w i)) := by
  obtain ⟨g, sq, anti⟩ := hf
  let l := (Finset.univ : Finset (Fin 15)).toList
  have nodup : l.Nodup := Finset.nodup_toList _
  have len : l.length = 15 := by simp [l]
  have hz (i : Fin 15) : (l.map g).prod * g i = g i * (l.map g).prod := by
    have count : l.countP (fun j => decide (j ≠ i)) = 14 := by
      have c := nodup.card_eq_countP (P := fun j => j ≠ i)
      simpa [l, Finset.filter_ne', Finset.card_erase_of_mem] using c.symm
    rw [move_letter g anti i l, count, show (14 : ℕ) = 2 * 7 by decide, pow_mul]
    simp
  obtain ⟨r, hr⟩ := hc _ (central_of_full_frame hA w nw g sq anti _ hz)
  have h := volume_sq g w sq anti l nodup
  rw [hr, ← map_mul, len, ← List.prod_toFinset w nodup, show l.toFinset = Finset.univ by
    simp [l], show Nat.choose 15 2 = 105 by decide,
    show (-1 : K) ^ 105 = -1 by simpa using (show Odd 105 by decide).neg_one_pow (α := K),
    neg_one_mul] at h
  exact ⟨r, ((algebraMap K A).injective h).symm⟩

end Kap15.Volume
