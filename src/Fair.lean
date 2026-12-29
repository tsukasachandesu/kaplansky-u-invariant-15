import Tower
namespace Kap15
open KaplanskyUInvariant QuadraticForm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H3.R1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
-- The pairing and direct limit argument is adapted to stages carrying a field embedding.
set_option maxHeartbeats 1200000 in
lemma stable_value (K₀ : Type) [Field K₀] [NeZero (2 : K₀)] [Countable K₀]
    (a₀ : Fin 15 → K₀) (Good : ∀ (E : Type) [Field E], (K₀ →+* E) → Prop)
    (seed : Good K₀ (RingHom.id K₀))
    (kept : ∀ (E : Type) [Field E] (p : K₀ →+* E), Good E p →
      ∀ x : Fin 15 → E, (∑ i, p (a₀ i) * x i ^ 2) = 0 → x = 0)
    (adv : ∀ (E : Type) [Field E] [Countable E] (p : K₀ →+* E), Good E p →
       ∀ b : Fin 16 → E, ∃ (L : Type) (_ : Field L) (_ : Countable L) (g : E →+* L),
       Good L (g.comp p) ∧ ∃ y : Fin 16 → L, y ≠ 0 ∧ (∑ i, g (b i) * y i ^ 2) = 0) :
    IsUInvariant 15 := by
  classical
  let Valid : ∀ (E : Type) [Field E], Type := fun E _ =>
    {p : K₀ →+* E // Countable E ∧ Good E p}
  let Stage : Type 1 :=
    Σ (E : Type) (k : Field E), @Valid E k × (ℕ → ℕ → Fin 16 → E)
  let Link : ∀ (E L : Type) [Field E] [Field L], Type := fun E L _ _ => E →+* L
  let Carries : ∀ (E L : Type) [Field E] [Field L], Valid E → Valid L → (E →+* L) →
      (Fin 16 → E) → Prop := fun E L _ _ p q g b =>
    q.val = g.comp p.val ∧ ∃ y : Fin 16 → L, y ≠ 0 ∧ (∑ i, g (b i) * y i ^ 2) = 0
  obtain ⟨e₀, he₀⟩ := exists_surjective_nat (Fin 16 → K₀)
  let base : Stage := ⟨K₀, inferInstance, ⟨RingHom.id K₀, inferInstance, seed⟩, fun _ => e₀⟩
  have hadv : ∀ (t : ℕ) (st : Stage),
      ∃ (st' : Stage) (g : @Link st.1 st'.1 st.2.1 st'.2.1),
        @Carries st.1 st'.1 st.2.1 st'.2.1 st.2.2.1 st'.2.2.1 g
          (st.2.2.2 (Nat.unpair t).1 (Nat.unpair t).2) ∧
        Function.Surjective (st'.2.2.2 (t + 1)) ∧
        (∀ r idx j, r ≠ t + 1 → st'.2.2.2 r idx j =
          @DFunLike.coe (@Link st.1 st'.1 st.2.1 st'.2.1) st.1 (fun _ => st'.1) _ g (st.2.2.2 r idx j)) := by
    intro t ⟨E, hE, ⟨p, hC, hp⟩, S⟩
    let _ : Field E := hE
    have _ : Countable E := hC
    obtain ⟨L, hL, hCL, g, hg, hy⟩ := adv E p hp (S (Nat.unpair t).1 (Nat.unpair t).2)
    obtain ⟨e, he⟩ := exists_surjective_nat (Fin 16 → L)
    let S' : ℕ → ℕ → Fin 16 → L := fun r idx =>
      if r = t + 1 then e idx else fun j => g (S r idx j)
    let st' : Stage := ⟨L, hL, ⟨g.comp p, hCL, hg⟩, S'⟩
    refine ⟨st', g, ⟨rfl, hy⟩, ?_, ?_⟩
    · intro w
      obtain ⟨idx, hidx⟩ := he w
      exact ⟨idx, by change S' (t + 1) idx = w; simp [S', hidx]⟩
    · intro r idx j hr
      change S' r idx j = g (S r idx j)
      simp [S', hr]
  have htower_ex : ∃ (tower : ℕ → Stage),
      Function.Surjective ((tower 0).2.2.2 0) ∧
      ∀ t : ℕ,
        ∃ (f : @Link (tower t).1 (tower (t + 1)).1 (tower t).2.1 (tower (t + 1)).2.1),
          @Carries (tower t).1 (tower (t + 1)).1 (tower t).2.1 (tower (t + 1)).2.1
            (tower t).2.2.1 (tower (t + 1)).2.2.1 f ((tower t).2.2.2 (Nat.unpair t).1 (Nat.unpair t).2) ∧
          Function.Surjective ((tower (t + 1)).2.2.2 (t + 1)) ∧
          (∀ r idx j, r ≠ t + 1 → (tower (t + 1)).2.2.2 r idx j =
            @DFunLike.coe (@Link (tower t).1 (tower (t + 1)).1 (tower t).2.1 (tower (t + 1)).2.1)
              (tower t).1 (fun _ => (tower (t + 1)).1) _ f ((tower t).2.2.2 r idx j)) :=
    ⟨Nat.rec base fun t st => Classical.choose (hadv t st), he₀,
      fun t => Classical.choose_spec (hadv t _)⟩
  obtain ⟨tower, hsurj0, hstep_ex⟩ := htower_ex
  let K : ℕ → Type := fun t => (tower t).1
  let hFK : ∀ t, Field (K t) := fun t => (tower t).2.1
  let _ : ∀ t, Field (K t) := hFK
  let step : ∀ t, K t →+* K (t + 1) := fun t => Classical.choose (hstep_ex t)
  let p : ∀ t, K₀ →+* K t := fun t => (tower t).2.2.1.val
  have hp : ∀ t, p (t + 1) = (step t).comp (p t) :=
    fun t => (Classical.choose_spec (hstep_ex t)).1.1
  have hstep_kill : ∀ t, ∃ y : Fin 16 → K (t + 1), y ≠ 0 ∧
      (∑ j : Fin 16, step t ((tower t).2.2.2 (Nat.unpair t).1 (Nat.unpair t).2 j) * y j ^ 2) = 0 :=
    fun t => (Classical.choose_spec (hstep_ex t)).1.2
  have hstep_surj : ∀ r : ℕ, Function.Surjective ((tower r).2.2.2 r) := by
    intro r
    cases r with
    | zero => exact hsurj0
    | succ t => exact (Classical.choose_spec (hstep_ex t)).2.1
  have hstep_S : ∀ t r idx j, r ≠ t + 1 →
      (tower (t + 1)).2.2.2 r idx j = step t ((tower t).2.2.2 r idx j) :=
    fun t => (Classical.choose_spec (hstep_ex t)).2.2
  obtain ⟨F, hF, emb, hemb_step, hlift⟩ := exists_direct_limit_of_steps K step
  let f := (emb 0).comp (p 0)
  have : NeZero (2 : F) := NeZero.nat_of_injective (n := 2) f.injective
  have compat : ∀ t c, emb t (p t c) = f c := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro c
      rw [hp t, RingHom.comp_apply, hemb_step, ih]
  refine ⟨F, hF, inferInstance, isGreatest_anisotropicDims_of_forms F (fun i => f (a₀ i)) ?_ ?_⟩
  · intro x hx
    obtain ⟨N, w, hw⟩ := hlift 15 x
    have hw0 : w = 0 := by
      apply kept (K N) (p N) (tower N).2.2.1.property.2
      apply (emb N).injective
      rw [map_sum, map_zero]
      have hterm : ∀ i, emb N (p N (a₀ i) * w i ^ 2) = f (a₀ i) * x i ^ 2 := by
        intro i
        rw [map_mul, map_pow, compat, ← hw i]
      simpa only [hterm] using hx
    funext i
    simp [hw i, hw0]
  intro w
  have hemb_S : ∀ {r t : ℕ} (h : r ≤ t) (idx : ℕ) (j : Fin 16),
      emb t ((tower t).2.2.2 r idx j) = emb r ((tower r).2.2.2 r idx j) := by
    intro r t
    induction t with
    | zero =>
      intro h idx j
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero h
      rfl
    | succ t ih =>
      intro h idx j
      by_cases hrt : r ≤ t
      · have hne : r ≠ t + 1 := by omega
        rw [hstep_S t r idx j hne, hemb_step t, ih hrt idx j]
      · have hr : r = t + 1 := by omega
        subst hr
        rfl
  obtain ⟨r, wr, hwr⟩ := hlift 16 w
  obtain ⟨idx, hidx⟩ := hstep_surj r wr
  let n := Nat.pair r idx
  have hunp : Nat.unpair n = (r, idx) := Nat.unpair_pair r idx
  have hrn : r ≤ n := Nat.left_le_pair r idx
  obtain ⟨y, hy_ne, hy_eq⟩ := hstep_kill n
  refine ⟨fun j => emb (n + 1) (y j), ?_, ?_⟩
  · intro hy0
    apply hy_ne
    funext j
    exact (emb (n + 1)).injective (by simpa using congrFun hy0 j)
  · have hmap := congrArg (emb (n + 1)) hy_eq
    rw [map_sum, map_zero] at hmap
    have hterm : ∀ j : Fin 16,
        emb (n + 1) (step n ((tower n).2.2.2 (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) =
          w j * (emb (n + 1) (y j)) ^ 2 := by
      intro j
      rw [map_mul, map_pow, hemb_step n, hunp, hemb_S hrn idx j]
      have hj : (tower r).2.2.2 r idx j = wr j := congrFun hidx j
      rw [hj, ← hwr j]
    simpa only [hterm] using hmap

end Kap15
