import Extension

/-!
# The numerical bounds on the two towers in §10 for dimension 15

A chart path records a sequence of actual field extensions. The coefficients
of each intermediate form may live in the field reached so far.
-/

namespace Kap15
open Index

inductive ChartPath : ∀ (K : Type) [Field K] (E : Type) [Field E],
    (K →+* E) → List ℕ → Prop
  | nil (K : Type) [Field K] : ChartPath K K (RingHom.id K) []
  | cons {K E : Type} [Field K] [Field E] {m : ℕ} (b : Fin (m+3) → K)
      (hb : ∀ i, b i ≠ 0) [Fact (∀ t : ChartFrac K m, t ^ 2 ≠ radicand b + 0*t)]
      {p : Chart b →+* E} {ds : List ℕ} (rest : ChartPath (Chart b) E p ds) :
      ChartPath K E (p.comp (algebraMap K (Chart b))) ((m+3) :: ds)

def nextExponent (h d : ℕ) := if 2*h + 3 ≤ d then h else h - 1

theorem next_exponent_spec (h m : ℕ) :
    nextExponent h (m+3) ≤ h ∧
    (nextExponent h (m+3) < h ∨ 2 * nextExponent h (m+3) ≤ m) := by
  unfold nextExponent
  split <;> omega

variable {K E : Type} [Field K] [Field E] {p : K →+* E} {ds : List ℕ}

theorem ChartPath.bound (path : ChartPath K E p ds) [hn : NeZero (2 : K)]
    {n h : ℕ} (a : Fin (2*n+1) → K) (ha : ∀ i, a i ≠ 0)
    (hi : IndexBound K h (OddEven a)) :
    IndexBound E (ds.foldl nextExponent h) (OddEven (fun i => p (a i))) := by
  revert hn
  induction path generalizing h with
  | nil => intro; exact hi
  | @cons K E instK instE m b hb hs p ds rest ih =>
    intro hn
    haveI : NeZero (2 : Chart b) :=
      NeZero.nat_of_injective (n := 2) (algebraMap K (Chart b)).injective
    obtain ⟨hg, hl⟩ := next_exponent_spec h m
    have hh := odd_bound_step (n := n) a ha hi b hb hg hl
    exact ih _ (fun i => (map_ne_zero _).mpr (ha i)) hh (hn := inferInstance)

theorem ChartPath.maximal [NeZero (2 : K)] (path : ChartPath K E p ds)
    {n : ℕ} (a : Fin (2*n+1) → K) (ha : ∀ i, a i ≠ 0)
    (hi : NoZeroDivisors (OddEven a)) (hd : ds.foldl nextExponent n = n) :
    NoZeroDivisors (OddEven (fun i => p (a i))) := by
  obtain ⟨hf, hr, _⟩ := cliffordEven_finrank_and_center (n := n) a ha
  haveI : Nontrivial (OddEven a) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hr]; positivity)
  have h₁ := path.bound (n := n) a ha (.division (le_refl n) hr)
  rw [hd] at h₁
  haveI : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) p.injective
  apply h₁.domain
  exact le_of_eq (cliffordEven_finrank_and_center (n := n)
    (fun i => p (a i)) (fun i => (map_ne_zero p).mpr (ha i))).2.1

/-- Four successive charts in the flag of a 16-form leave index at least 8. -/
theorem first_flag [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    (hi : LargeIndex a) (path : ChartPath K E p [16,14,12,10]) :
    IndexBound E 3 (EvenAlg (fun i => p (a i))) :=
  path.bound (n := 7) a ha (hi.bound ha)

/-- Three successive charts for the 15-form leave index at least 16. -/
theorem second_flag [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    (hi : LargeIndex a) (path : ChartPath K E p [15,13,11]) :
    IndexBound E 4 (EvenAlg (fun i => p (a i))) :=
  path.bound (n := 7) a ha (hi.bound ha)

/-- The 16,14,12 charts preserve the top index of a 9-form. -/
theorem residual_nine [NeZero (2 : K)] (a : Fin 9 → K) (ha : ∀ i, a i ≠ 0)
    (hi : NoZeroDivisors (OddEven (n := 4) a)) (path : ChartPath K E p [16,14,12]) :
    NoZeroDivisors (OddEven (n := 4) (fun i => p (a i))) :=
  path.maximal (n := 4) a ha hi rfl

theorem flag_bound_of_reached {f : K₀ →+* K} (hist : Reached K f)
    (path : ChartPath K E p [16,14,12,10]) :
    IndexBound E 3 (EvenAlg (fun i => p (coeff f i))) := by
  have := charZero_stage f
  exact first_flag (coeff_ne f) (index_tower hist) path

end Kap15
