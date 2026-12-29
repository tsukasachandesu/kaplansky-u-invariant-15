import H4TowerLevel
import H4TowerVolume

/-! # 一般値を含む二次式を持つ関係加群で五作用を分解 -/
noncomputable section
namespace Kap15.H4Coordinates.Cuts.Pencil.Cone
open MvPolynomial Module
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K]
variable {q : P K} {I J : Type} {u : Finset (Fin 5)} {i : Fin 5}
variable {N : Submodule (A q) (I → A q)} {w : I → ℕ} {x : I → A q} {n : ℤ}


def Splits (q : P K) : Prop :=
  ∀ (I : Type) [Fintype I] (w : I → ℕ) (N : Submodule (A q) (I → A q)) (h : Ready w N)
    (n : ℤ), ∃ U : Submodule K (level w N n),
      (∀ i : Fin 4, ∀ v ∈ U, h.action n i.succ v ∈ U) ∧
      IndependentPair (h.action n 0) U ∧ PairSpans (h.action n 0) U ⊤

theorem splits_for {F : Type} [Field F] [Algebra F K] [NeZero (2:F)]
    [NeZero (2:K)] {c : K} {s : F} {b : Fin 4 → F}
    (keep : PreservesFrame F c b (s * fourValues b)) (hb : ∀ i, b i ≠ 0) :
    Splits (diag (Fin.cons (α:=fun _ => K) (algebraMap F K s * c) (algebraMap F K ∘ b))) := by
  intro J _ u M h d
  refine split_five_for keep hb (h.action d 0) (fun i => h.action d i.succ) ?_ ?_ ?_ ?_
  · exact h.action_square rfl d 0
  · intro i
    simpa only [Fin.cons_succ,Function.comp_apply] using h.action_square rfl d i.succ
  · exact fun i j ne => h.action_anti rfl d _ _ (fun e => ne (Fin.succ_injective _ e))
  · exact fun i => h.action_anti rfl d _ _ (Fin.succ_ne_zero _)

theorem splits_of_keep {F : Type} [Field F] [Algebra F K] [NeZero (2:F)]
    [NeZero (2:K)] {c : K} (keep : PreservesSmall F c) {s : F} (hs : s ≠ 0)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) :
    Splits (diag (Fin.cons (α:=fun _ => K) (algebraMap F K s * c) (algebraMap F K ∘ b))) := by
  exact splits_for (keep.for_frame b (mul_ne_zero hs (fourValues_ne hb))) hb

theorem splits_diagonal {F : Type} [Field F] [NeZero (2:F)] {r : ℕ} (hr : 5 ≤ r)
    {z : F} (hz : z ≠ 0) {t : Fin r → F} (ht : ∀ i, t i ≠ 0)
    {s : F} (hs : s ≠ 0) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) :
    let L := Rational F r
    Splits (diag (Fin.cons (α:=fun _ => L)
      (algebraMap F L s * diagonalValue z t) (algebraMap F L ∘ b))) := by
  have : NeZero (2 : Rational F r) := ⟨fun h =>
    NeZero.ne (2:F) ((algebraMap F (Rational F r)).injective
      (by rw [map_ofNat,map_zero,h]))⟩
  exact splits_of_keep (preserves_diagonal hr hz ht) hs hb

#print axioms splits_of_keep
#print axioms splits_diagonal
end Kap15.H4Coordinates.Cuts.Pencil.Cone
end
