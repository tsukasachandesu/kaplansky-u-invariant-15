import H4EighthColumn

/-! # C6 の 14 個の同定を単位と一因子の作用から得る -/
noncomputable section
open AlgebraicGeometry TopologicalSpace Kap15 H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Work.T05.Weight H4.Work.T09.Direct H4.Work.T17
namespace H4.CommonField.Eighth.Sweeps
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
attribute [local instance] integral_model model_noetherian

variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    (S : Sweeps τ E) {W : Type*} [CommRing W] (j : W ≃+ CH (Target τ) 8)
    (c : W) (e : ℕ → W)

def factor (p : ℕ) := if p = 0 then c else e (p+1)

theorem names (unit : j 1 = reduce 8 (prime 0 (genericPoint (Target τ))))
    (act : ∀ p : ℕ, p < 7 → ∀ (x : CH (Target τ) 0),
      j.symm (reduce 8 (shift (grading τ) E (p+1) x)) = j.symm (reduce 8 x) * factor c e p) :
    Names S.moments.tests j c (special j e) := by
  have calcList (l : List ℕ) (ok : ∀ u ∈ l, u < 7) (x : CH (Target τ) 0) :
      j.symm (reduce 8 (applyList (shift (grading τ) E) l x)) =
        j.symm (reduce 8 x) * (l.map (factor c e)).prod := by
    induction l generalizing x with
    | nil => simp [applyList]
    | cons p l ih =>
      change j.symm (reduce 8 (applyList _ l (shift (grading τ) E (p+1) x))) = _
      rw [ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)),act p (ok p (by simp)),
        List.map_cons,List.prod_cons,mul_assoc]
  have formula (i : Fin 20) (hi : i ≠ 8) : col S.moments.tests i =
      j (((factors i).map (factor c e)).prod) := by
    apply j.symm.injective
    rw [AddEquiv.symm_apply_apply]
    change j.symm (reduce 8 (if i = 8 then incidence (root τ) (axis τ).val
      else column (grading τ) E i)) = _
    rw [if_neg hi,column,calcList _ (below i hi),← unit,AddEquiv.symm_apply_apply,one_mul]
  refine ⟨?_,?_,?_,?_,S.p8 j e,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    rw [formula _ (by decide)]
    apply congrArg j
  all_goals
    norm_num [show factors 1 = [0,0] from rfl,
      show factors 7 = [0,0,0,0,0] from rfl,
      show factors 0 = [1] from rfl,
      show factors 2 = [4] from rfl,
      show factors 4 = [1,2] from rfl,
      show factors 6 = [0,0,0,1] from rfl,
      show factors 5 = [0,0,2] from rfl,
      show factors 3 = [0,3] from rfl,
      show factors 19 = [0,0,0,0,0,2] from rfl,
      show factors 17 = [0,0,0,0,3] from rfl,
      show factors 15 = [0,0,0,4] from rfl,
      show factors 12 = [0,0,5] from rfl,
      show factors 9 = [0,6] from rfl,factor,special] <;> ring

#print axioms names
end H4.CommonField.Eighth.Sweeps
end
