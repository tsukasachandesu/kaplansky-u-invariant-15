import PowerGrowth

/-! The top difference of the affine polynomial filtration, without counting monomials. -/
noncomputable section
namespace Kap15.Hilbert
open MvPolynomial Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F : Type} [Field F] {ι : Type}

variable (F) in
def pieces (s : Finset ι) : Submodule F (MvPolynomial ι F) :=
  1 ⊔ span F (X '' (s : Set ι))

theorem pieces_fg (s : Finset ι) : (pieces F s).FG :=
  finite_one.sup (fg_span (s.finite_toSet.image _))

theorem pieces_one (s : Finset ι) : 1 ≤ pieces F s := le_sup_left

theorem pieces_X {s : Finset ι} {i : ι} (hi : i ∈ s) : X i ∈ pieces F s :=
  (show span F (X '' (s : Set ι)) ≤ pieces F s from le_sup_right) (subset_span ⟨i,hi,rfl⟩)

theorem pieces_insert [DecidableEq ι] (s : Finset ι) (i : ι) :
    pieces F (insert i s) = (F ∙ X i) ⊔ pieces F s := by
  rw [pieces, pieces, Finset.coe_insert, Set.image_insert_eq, span_insert, sup_left_comm]

variable (F) in
def erase [DecidableEq ι] (i : ι) : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
  aeval (fun j => if j = i then 0 else X j)

theorem erase_fixes [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) (n : ℕ)
    {p : MvPolynomial ι F} (h : p ∈ pieces F s ^ n) : erase F i p = p := by
  have step : ∀ x ∈ pieces F s, erase F i x = x := by
    rw [pieces, Submodule.one_eq_span, ← span_union]
    intro x hx
    induction hx using span_induction with
    | mem x hx =>
      rcases hx with h|⟨j,hj,rfl⟩
      · rw [Set.mem_singleton_iff.mp h, map_one]
      · have hji : j ≠ i := by rintro rfl; exact hi hj
        simp [erase, hji]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul r x _ hx => rw [map_smul, hx]
  induction n generalizing p with
  | zero =>
    rw [pow_zero] at h
    exact step _ (pieces_one s h)
  | succ n ih =>
    rw [pow_succ] at h
    exact Submodule.mul_induction_on h (fun x hx y hy => by rw [map_mul, ih hx, step y hy])
      (fun x y hx hy => by rw [map_add, hx, hy])

theorem diff_pieces [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) (n : ℕ) :
    diff (growth (pieces F (insert i s))) n = growth (pieces F s) (n+1) := by
  let A := pieces F s ^ (n+1)
  let B := (F ∙ X i) * pieces F (insert i s)^n
  have hd : A ⊓ B = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro p hp
    have hf := erase_fixes hi (n+1) hp.1
    obtain ⟨q, _, he⟩ := mem_span_singleton_mul.mp hp.2
    rw [← he, map_mul] at hf
    have hx : erase F i (X i) = 0 := by simp [erase]
    rw [hx,zero_mul,he] at hf
    exact hf.symm
  have h := dim_sup A B ((pieces_fg s).pow (n+1))
    ((fg_span_singleton _).mul ((pieces_fg _).pow n))
  rw [hd, show dim (⊥ : Submodule F (MvPolynomial ι F)) = 0 by simp [dim], add_zero] at h
  have e : pieces F (insert i s) ^ (n+1) = A ⊔ B := by
    unfold A B
    rw [pieces_insert, sup_pow]
  rw [diff_apply, growth, growth, e, h]
  unfold B
  rw [dim_mul (X_ne_zero i)]
  abel

theorem pieces_lead (F : Type) [Field F] (s : Finset ι) :
    Lead s.card (growth (pieces F s)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty]
    apply Filter.Eventually.of_forall
    intro i
    simp [pieces, growth, dim_one]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    apply Lead.one_more
    exact (ih.shift_sum 1).congr fun k => (diff_pieces hi k).symm

theorem polynomial_cover [Fintype ι] (p : MvPolynomial ι F) :
    ∃ k : ℕ, p ∈ pieces F (Finset.univ : Finset ι) ^ k := by
  let V := pieces F (Finset.univ : Finset ι)
  have hV : Monotone (fun k : ℕ => V^k) := power_grows (pieces_one _)
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    rw [pow_zero]
    have e : MvPolynomial.C a = a • (1 : MvPolynomial ι F) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [e]
    exact smul_mem _ _ (Submodule.one_le.mp le_rfl)
  | add p q hp hq =>
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    exact ⟨max i j, add_mem (hV (le_max_left i j) hi) (hV (le_max_right i j) hj)⟩
  | mul_X p i hp =>
    obtain ⟨j,hj⟩ := hp
    exact ⟨j+1, by rw [pow_succ]; exact mul_mem_mul hj (pieces_X (Finset.mem_univ i))⟩

end Kap15.Hilbert
end
