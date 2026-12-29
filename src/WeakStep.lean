import Component
import SmallPlanes

/-!
# Algebraic alternatives in the weak 9-to-10 step

If the 9-form's even Clifford algebra ceases to be a division algebra,
the 10-form is anisotropic, has trivial signed discriminant, and has a
Clifford component with the given division algebra as its image.
-/

namespace Kap15.Nine
open Index CliffordAlgebra

variable {K E : Type} [Field K] [Field E]

abbrev NineAlg (a : Fin 9 → K) := OddEven (n := 4) a

def TenData (a : Fin 9 → K) (b : Fin 10 → K) : Prop :=
  Aniso b ∧ IsSquare (-(∏ i, b i)) ∧ Frame (A := NineAlg a) (weights b) ∧
    ∃ f : even (Diag b) →ₐ[K] NineAlg a, Function.Surjective f

def KeepsDivision (a : Fin 9 → K) (p : K →+* E) : Prop :=
  NoZeroDivisors (NineAlg (fun i => p (a i)))

set_option maxHeartbeats 850000 in
theorem ten_data [NeZero (2 : K)] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (NineAlg a)) {b : Fin 10 → K} (hb : ∀ i, b i ≠ 0)
    [Fact (∀ t : ChartFrac K 7, t^2 ≠ radicand (m := 7) b + 0*t)]
    (h : ¬ KeepsDivision a (algebraMap K (Chart (m := 7) b))) :
    TenData a b := by
  haveI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  have hf := frame_of_drop (b := b) ha hd h
  obtain ⟨f, hs⟩ := component ha hb hf
  have hr := (cliffordEven_finrank_and_center (n := 4) a ha).2.1
  have : Nontrivial (NineAlg a) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [hr]; decide)
  exact ⟨aniso_of_even_map (m := 7) hb f, signed_det ha hb hf, hf, f, hs⟩

set_option maxHeartbeats 950000 in
theorem weak_alternative [hn : NeZero (2 : K)] {a : Fin 9 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (NineAlg a)) {p : K →+* E} (hp : ChartPath K E p [10]) :
    KeepsDivision a p ∨
      ∃ b : Fin 10 → K, TenData a b ∧
        ∃ j : Chart (m := 7) b →+* E, Function.Bijective j ∧
          ∀ x, j (algebraMap K (Chart (m := 7) b) x) = p x := by
  cases hp with
  | cons b hb tail =>
    cases tail with
    | nil =>
      by_cases h : KeepsDivision a (algebraMap K (Chart (m := 7) b))
      · exact Or.inl h
      exact Or.inr ⟨b, ten_data ha hd hb h, RingHom.id _, Function.bijective_id, fun _ => rfl⟩

end Kap15.Nine
