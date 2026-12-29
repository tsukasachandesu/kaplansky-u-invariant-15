import DiagonalStep

/-!
# Realizing the 3-plane flag and the residual 9-form
-/

namespace Kap15
open QuadraticMap PfTenKNWittSplitting PfTenKNWittBaseChange PfTenKNEvenCliffordBaseChange

variable {K L E : Type} [Field K] [Field L] [Field E]

theorem ChartPath.trans {p : K →+* L} {r : L →+* E} {s t : List ℕ}
    (hs : ChartPath K L p s) (ht : ChartPath L E r t) :
    ChartPath K E (r.comp p) (s ++ t) := by
  induction hs with
  | nil => exact ht
  | cons b hb _ ih => exact .cons b hb (ih ht)

theorem ChartPath.neTwo [NeZero (2 : K)] {p : K →+* E} {s : List ℕ}
    (_hs : ChartPath K E p s) : NeZero (2 : E) :=
  NeZero.nat_of_injective (n := 2) p.injective

theorem chart_exists [NeZero (2 : K)] {m : ℕ}
    (a : Fin (m+3) → K) (ha : ∀ i, a i ≠ 0) :
    ∃ (F : Type) (_ : Field F) (p : K →+* F) (c : Fin (m+1) → F),
      ChartPath K F p [m+3] ∧ (∀ i, c i ≠ 0) ∧
      SplitsOne (n := m) (fun i => p (a i)) c := by
  have := chart_field a ha
  obtain ⟨c, hc, e⟩ := chart_residual a ha
  exact ⟨Chart a, inferInstance, algebraMap K (Chart a), c,
    .cons a ha (.nil _), hc, e⟩

def SplitsThree {m : ℕ} (a : Fin (m+7) → K) (c : Fin (m+1) → K) : Prop :=
  Nonempty ((Diag a).IsometryEquiv (addPlane (addPlane (addPlane (Diag c)))))

theorem SplitsOne.map [NeZero (2 : K)] {n : ℕ} {a : Fin (n+3) → K} {c : Fin (n+1) → K}
    (h : SplitsOne a c) (p : K →+* E) :
    SplitsOne (n := n) (fun i => p (a i)) (fun i => p (c i)) := by
  letI : Algebra K E := p.toAlgebra
  letI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨e⟩ := h
  exact ⟨(baseChangeDiagonal (E := E) a).symm.trans
    ((baseChangeIsometry (E := E) e).trans (planeBase (baseChangeDiagonal (E := E) c)))⟩

theorem SplitsThree.of_steps {m : ℕ} {a : Fin (m+7) → K} {b : Fin (m+5) → K}
    {c : Fin (m+3) → K} {d : Fin (m+1) → K}
    (h₁ : SplitsOne (n := m+4) a b) (h₂ : SplitsOne (n := m+2) b c)
    (h₃ : SplitsOne c d) : SplitsThree a d := by
  obtain ⟨e⟩ := h₁
  obtain ⟨f⟩ := h₂
  obtain ⟨g⟩ := h₃
  let h := QuadraticMap.IsometryEquiv.refl (hyperbolicPlane K)
  exact ⟨e.trans ((f.trans (g.prod h)).prod h)⟩

theorem three_steps [NeZero (2 : K)] {m : ℕ} (a : Fin (m+7) → K) (ha : ∀ i, a i ≠ 0) :
    ∃ (F : Type) (_ : Field F) (p : K →+* F) (c : Fin (m+1) → F),
      ChartPath K F p [m+7, m+5, m+3] ∧ (∀ i, c i ≠ 0) ∧
        SplitsThree (m := m) (fun i => p (a i)) c := by
  obtain ⟨E₁, _, p, b, hp, hb, ep⟩ := chart_exists (m := m+4) a ha
  have := hp.neTwo
  obtain ⟨E₂, _, r, c, hr, hc, er⟩ := chart_exists (m := m+2) b hb
  have := hr.neTwo
  obtain ⟨E₃, _, s, d, hs, hd, es⟩ := chart_exists (m := m) c hc
  exact ⟨E₃, inferInstance, (s.comp r).comp p, d, hp.trans (hr.trans hs), hd,
    SplitsThree.of_steps (m := m) (ep.map (s.comp r)) (er.map s) es⟩

theorem residual_division [NeZero (2 : K)] {a : Fin 15 → K} {c : Fin 9 → K}
    (hi : IndexBound K 4 (EvenAlg a)) (hc : ∀ i, c i ≠ 0)
    (he : SplitsThree (m := 8) a c) : NoZeroDivisors (OddEven (n := 4) c) := by
  letI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨e⟩ := he
  obtain ⟨hf, hd, _⟩ := Index.cliffordEven_finrank_and_center (n := 4) c hc
  exact division_after_three_planes hi
    ((evenEquivOfIsometry e).trans (diagonalThreePlanes (m := 8) c (hc 0))) hd

theorem q_flag [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a) :
    ∃ (E : Type) (_ : Field E) (p : K →+* E) (c : Fin 9 → E),
      ChartPath K E p [15,13,11] ∧ (∀ i, c i ≠ 0) ∧
        SplitsThree (m := 8) (fun i => p (a i)) c ∧ NoZeroDivisors (OddEven (n := 4) c) := by
  obtain ⟨E, hE, p, c, hp, hc, he⟩ := three_steps (m := 8) a ha
  have := hp.neTwo
  exact ⟨E, hE, p, c, hp, hc, he, residual_division (second_flag ha hi hp) hc he⟩

end Kap15
