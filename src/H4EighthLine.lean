import H4EighthWords

/-! # 部分束の一次漸化式から商束の全比較を導く

試験束の一次作用 F に対する U_{p+1} + F U_p = 0 を法 2 で用いる。
U は階数 6 で打ち切るので p = 6 が終端となる。第 8 次の式は自動である。
-/
noncomputable section
open AlgebraicGeometry TopologicalSpace Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.FlagTests
open H4.Work.T05.Weight H4.Work.T09 H4.Work.T09.Direct H4.Work.T17
namespace H4.CommonField.Eighth.Sweeps
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
attribute [local instance] integral_model model_noetherian
variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} {X : Scheme.{0}} [IsIntegral X] {c : Op X}
    {ρ : CH X 0 →+ CH (Target τ) 0}


/-- 部分束の積だけで検査する。p = 6 では第一項が恒等的に消える。 -/
def LineStep (c : Op X) (ρ : CH X 0 →+ CH (Target τ) 0) (S : Sweeps τ E) : Prop :=
  ∀ a b (h : Shape a b), let B := S.row a b h
    ∀ n p : ℕ, p < 7 → n+(p+1) ≤ 8 → ∀ x, Word (rankSix c) n x →
      reduce 2 (B.move (ρ (rankSix c (p+1) x))) +
        reduce 2 (fiberC B.qp B.π B.line 1 (B.move (ρ (rankSix c p x)))) = 0

private theorem in_subbundle {d x} (w : Word (quotientChern c) d x) :
    x ∈ words (rankSix c) d := by
  induction w with
  | unit => exact AddSubgroup.subset_closure Word.unit
  | mul i hi _ ih =>
    refine inverse_closed (words (rankSix c)) ?_ _ _ _ ih
    intro j pos le _ _ hz
    have e := Frame.mul_mem (rankSix c) j pos hz
    rwa [rankSix,if_neg pos.ne',if_pos le] at e

/-- 逆級数の係数を一つずつ取り出す。作用素の可換性は不要。 -/
theorem LineStep.wordStep (s : LineStep c ρ S) : WordStep (quotientChern c) ρ S := by
  intro a b h B
  let m := (reduce 2).comp (B.move.comp ρ)
  let f := (reduce 2).comp ((fiberC B.qp B.π B.line 1).comp (B.move.comp ρ))
  have step (n p : ℕ) (bound : n+(p+1) ≤ 8) (x) (hx : x ∈ words (rankSix c) n) :
      m (rankSix c (p+1) x) + f (rankSix c p x) = 0 := by
    by_cases hp : p < 7
    · let k := m.comp (rankSix c (p+1)) + f.comp (rankSix c p)
      have sub : words (rankSix c) n ≤ k.ker :=
        (AddSubgroup.closure_le _).mpr fun y w => s a b h n p hp bound y w
      exact sub hx
    · rw [rankSix,if_neg (by omega),if_neg (by omega),rankSix,if_neg (by omega),if_neg (by omega)]
      simp
  have coeff (n p : ℕ) (bound : n+(p+1) ≤ 8) (x) (hx : x ∈ words (rankSix c) n) :
      m (quotientChern c (p+1) x) = if p = 0 then f x else 0 := by
    induction p using Nat.strong_induction_on generalizing n x with
    | h p ih =>
      have e := congrArg m (inverse_coeff c (p+1) (by omega) x)
      rw [Finset.sum_range_succ,Nat.sub_self,rankSix_zero,map_add,map_add,map_sum,map_zero] at e
      by_cases hp : p = 0
      · subst p
        simp only [Finset.sum_range_zero,zero_add] at e
        rw [if_pos rfl]
        exact add_left_cancel (e.trans (step n 0 bound x hx).symm)
      rw [if_neg hp]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hp))] at e
      · rw [Nat.add_sub_cancel,ih 0 (by omega) (n+p) (by omega) _
            (Frame.mul_mem _ _ (by omega) hx),if_pos rfl,← add_assoc,step n p bound x hx,zero_add] at e
        exact e
      · intro j hj hj0
        have lt := Finset.mem_range.mp hj
        rw [ih j lt (n+(p+1-(j+1))) (by omega) _
          (Frame.mul_mem _ _ (by omega) hx),if_neg hj0]
  intro n p bound x w
  refine (coeff n p bound x (in_subbundle w)).trans ?_
  by_cases hp : p = 0
  · subst p
    rw [if_pos rfl]
    rfl
  rw [if_neg hp]
  exact (testedC_mod_two _ _ _ p (Nat.pos_of_ne_zero hp) _).symm

#print axioms LineStep.wordStep
end H4.CommonField.Eighth.Sweeps
end
