import SectionLead

/-!
# Powers of the two-dimensional space of polynomials of degree at most one
-/

namespace Kap15.Hilbert
open scoped Pointwise
open Module Submodule
variable {F K L T : Type} [Field F] [Field K] [Field L] [Field T]

theorem line_pow (t : T) (n : ℕ) :
    ({1,t} : Set T)^n = Set.range (fun i : Fin (n+1) => t ^ i.val) := by
  induction n with
  | zero =>
    ext z
    simp [Set.mem_one]
  | succ n ih =>
    rw [pow_succ,ih]
    ext z
    constructor
    · rintro ⟨u,⟨i,rfl⟩,v,(rfl|hv),rfl⟩
      · exact ⟨i.castSucc,by simp⟩
      · rw [Set.mem_singleton_iff.mp hv]
        exact ⟨i.succ,by simp [pow_succ]⟩
    · rintro ⟨i,rfl⟩
      induction i using Fin.cases with
      | zero => exact ⟨_,⟨0,rfl⟩,1,Set.mem_insert _ _,by simp⟩
      | succ i => exact ⟨_,⟨i,rfl⟩,t,by simp,by simp [pow_succ]⟩

theorem rat_pow_li (L : Type) [Field L] (n : ℕ) :
    LinearIndependent L (fun i : Fin (n+1) => (RatFunc.X : RatFunc L) ^ i.val) := by
  let f := (IsScalarTower.toAlgHom L (Polynomial L) (RatFunc L)).toLinearMap
  have hi : Function.Injective f := IsFractionRing.injective _ _
  have h := ((Polynomial.basisMonomials L).linearIndependent.comp (fun i : Fin (n+1) => i.val)
      Fin.val_injective).map' f (LinearMap.ker_eq_bot.mpr hi)
  have he (i : ℕ) : f (Polynomial.monomial i 1) = (RatFunc.X : RatFunc L) ^ i := by
    rw [←Polynomial.X_pow_eq_monomial]
    change algebraMap (Polynomial L) (RatFunc L) _ = _
    rw [map_pow,RatFunc.algebraMap_X]
  simpa only [Function.comp_def,Polynomial.coe_basisMonomials,he] using h

theorem rat_linear_rank (L : Type) [Field L] (n : ℕ) :
    finrank L ((span L ({1,RatFunc.X} : Set (RatFunc L)))^n : Submodule L (RatFunc L)) =
      n + 1 := by
  rw [Submodule.span_pow,line_pow,finrank_span_eq_card (rat_pow_li L n),Fintype.card_fin]

theorem expand_constant (F : Type) [Field F] [Algebra F K] [Algebra K T] [Algebra F T]
    [IsScalarTower F K T] (A : Submodule K T) (ha : A.FG) (h1 : 1 ∈ A) :
    ∃ U : Submodule F T, U.FG ∧ 1 ≤ U ∧ extend K U = A := by
  classical
  obtain ⟨s,hs⟩ := ha
  refine ⟨span F (insert 1 (s : Set T)),fg_span (s.finite_toSet.insert _),
    Submodule.one_le.mpr (subset_span (Set.mem_insert _ _)),?_⟩
  rw [extend,span_span_of_tower,span_insert,hs,sup_eq_right.mpr]
  exact span_le.mpr (Set.singleton_subset_iff.mpr h1)

theorem mul_top_rank [Algebra K L] [Algebra L T] [Algebra K T] [IsScalarTower K L T]
    (V : Submodule K T) :
    finrank K (V * (⊤ : Submodule K L).map (IsScalarTower.toAlgHom K L T).toLinearMap :
      Submodule K T) = finrank K L * finrank L (extend L V) := by
  rw [mul_comm,map_mul_eq_action,finrank_mul_finrank]
  have he : (⊤ : Submodule K L) • V = (extend L V).restrictScalars K := by
    apply le_antisymm
    · apply Submodule.smul_le.mpr
      intro a _ u hu
      exact (extend L V).smul_mem a (subset_span hu)
    · intro x hx
      change x ∈ span L (V : Set T) at hx
      induction hx using span_induction with
      | mem x hx => simpa using! smul_mem_smul (show (1 : L) ∈ (⊤ : Submodule K L) from mem_top) (show x ∈ V from hx)
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul a x _ hx =>
        refine Submodule.smul_induction_on
          (p := fun z => a • z ∈ (⊤ : Submodule K L) • V) hx ?_ ?_
        · intro b _ y hy
          rw [←mul_smul]
          exact smul_mem_smul (show a * b ∈ (⊤ : Submodule K L) from mem_top) hy
        · intro y z hy hz
          rw [smul_add]
          exact add_mem hy hz
  rw [he]
  rfl

end Kap15.Hilbert
