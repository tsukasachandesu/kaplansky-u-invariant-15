import H4TowerCayleyDisc

/-! # 直交する一本から極大等方枠を取り出す

符号付き判別式と Kap15.Subform.Gram.witt_up を組み合わせる。
九変数・十変数と十五変数・十六変数を同じ形で扱う。
-/
noncomputable section
namespace H4.Tower.Cayley
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000

variable {F E L : Type} [Field F] [Field E] [Field L] {n d r : ℕ}

open Kap15 Kap15.Subform Module QuadraticMap

theorem witt_ge {a : Fin n → F} {u : Fin r → Fin n → F}
    (hi : LinearIndependent F u) (ho : ∀ i j, B a (u i) (u j) = 0)
    (h : WittBound (Diag a) d) : r ≤ d := by
  have hg : Gram a u (fun _ => 0) := by intro i j; simp [ho]
  have hinj : Function.Injective (Subform.combine u) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx =>
      funext (Fintype.linearIndependent_iff.mp hi x hx))
  have le := h (Fin r → F) (Subform.combine u) hinj (fun x => by
    rw [diag_Q, hg.combine_Q]; simp [Q])
  simpa using le

theorem get_frame [NeZero (2 : F)] {a : Fin d → F}
    (bad : ¬ WittBound (Diag a) n) :
    ∃ v : Fin (n+1) → Fin d → F, LinearIndependent F v ∧
      ∀ i j, B a (v i) (v j) = 0 := by
  unfold WittBound at bad
  push Not at bad
  obtain ⟨W, _, _, _, f, hf, hz, hw⟩ := bad
  let w := finBasis F W
  let u := fun i => f (w i)
  have li : LinearIndependent F u := w.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  have ho (i j) : B a (u i) (u j) = 0 := by
    apply mul_left_cancel₀ (NeZero.ne (2 : F))
    rw [mul_zero,← polar_diag]
    change polar (Diag a) (f (w i)) (f (w j)) = 0
    rw [polar,← map_add,hz,hz,hz,sub_zero,sub_zero]
  let z := Fin.castLEEmb (show n+1 ≤ finrank F W from hw)
  exact ⟨u ∘ z,li.comp z z.injective,fun i j => ho _ _⟩

theorem extend [NeZero (2 : F)] {a : Fin (2*n+1) → F} {b : Fin (2*n+2) → F}
    (hb : ∀ i, b i ≠ 0) (hd : IsSquare ((-1:F)^(n+1) * ∏ i, b i))
    {g : Fin (2*n+1) → Fin (2*n+2) → F} (hg : Gram b g a)
    {u : Fin n → Fin (2*n+2) → F} (hi : LinearIndependent F u)
    (ho : ∀ i j, B b (u i) (u j) = 0) (hn : n ≠ 0) :
    ∃ v : Fin n → Fin (2*n+1) → F, LinearIndependent F v ∧
      ∀ i j, B a (v i) (v j) = 0 := by
  have bad : ¬ WittBound (Diag a) (n-1) := by
    intro bound
    have gram : Gram b g (fun i => 1 * a i) := by simpa using hg
    have w := gram.witt_up one_ne_zero bound (h := n) (by omega)
    have h := witt_ge hi ho (skip hb hd w).2
    omega
  have g' := get_frame bad
  rwa [show n-1+1 = n by omega] at g'

theorem orthogonal [NeZero (2 : F)] {a : Fin (2*(n+1)+1) → F}
    {b : Fin (2*(n+1)+2) → F} (hb : ∀ i, b i ≠ 0)
    (hd : IsSquare ((-1:F)^(n+2) * ∏ i, b i))
    {g : Fin (2*(n+1)+1) → Fin (2*(n+1)+2) → F} (hg : Gram b g a)
    {u : Fin n → Fin (2*(n+1)+2) → F} (hi : LinearIndependent F u)
    (ho : ∀ i j, B b (u i) (u j) = 0)
    {y : Fin (2*(n+1)+2) → F} (hy : Diag b y = 0)
    (avoid : y ∉ Submodule.span F (Set.range u)) (hp : ∀ i, B b y (u i) = 0) :
    ∃ v : Fin (n+1) → Fin (2*(n+1)+1) → F, LinearIndependent F v ∧
      ∀ i j, B a (v i) (v j) = 0 := by
  apply extend hb hd hg (hi.finCons avoid) _ (Nat.succ_ne_zero _)
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_zero, Fin.cons_succ]
  · rwa [Bself, ← diag_Q]
  · exact hp _
  · rw [Bsym]; exact hp _
  · exact ho _ _

#print axioms get_frame
#print axioms extend
#print axioms orthogonal
end H4.Tower.Cayley
end
