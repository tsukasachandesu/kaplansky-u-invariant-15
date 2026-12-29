import H4SeedSmall
import H4SeedBuild

/-!
# 初期体の Chow 群の二通りの生成

逆級数の漸化式により、部分束の六つの作用で閉じる次数付き部分群は
商束の作用でも閉じる。整数係数と法 8 の両方で全部の次数を扱う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
namespace H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.LM.Corrected Product

variable {P X : Scheme.{0}} {p : P ⟶ Spec (.of K₀)} {D : Planes p}
  {l : Stage X P} {ρ : CH P 0 →+ CH X 0} {U : Op P}

theorem inverse_closed (B : ℕ → AddSubgroup (CH P 0))
    (h : ∀ i, 0 < i → i ≤ 6 → ∀ d x, x ∈ B d → U i x ∈ B (d+i))
    (i d : ℕ) (x : CH P 0) (hx : x ∈ B d) : quotientChern U i x ∈ B (d+i) := by
  have stable (d : ℕ) (x : CH P 0) (hx : x ∈ B d) (j : ℕ) : rankSix U j x ∈ B (d+j) := by
    by_cases hj : j = 0
    · subst j; exact hx
    by_cases he : j ≤ 6
    · rw [rankSix,if_neg hj,if_pos he]; exact h j (by omega) he _ _ hx
    · rw [rankSix,if_neg hj,if_neg he]; exact AddSubgroup.zero_mem _
  induction i using Nat.strong_induction_on generalizing d x with
  | h i ih =>
    cases i with
    | zero => rw [quotient_zero]; exact hx
    | succ i =>
      have eq := inverse_coeff U (i+1) (by omega) x
      rw [Finset.sum_range_succ,Nat.sub_self,rankSix_zero,← add_assoc] at eq
      rw [eq_neg_of_add_eq_zero_right eq]
      apply AddSubgroup.neg_mem
      refine AddSubgroup.add_mem _ (stable d x hx _) (AddSubgroup.sum_mem _ ?_)
      intro j hj
      have := Finset.mem_range.mp hj
      have hc := ih (j+1) (by omega) _ _ (stable d x hx (i+1-(j+1)))
      rwa [show d+(i+1-(j+1))+(j+1) = d+(i+1) by omega] at hc

variable [IsIntegral P]

theorem Chain.graded_generation (a : Chain D (rankSix U) (quotientChern U) 15 l ρ)
    (d : ℕ) :
    degree P 0 d = words (quotientChern U) d ∧ degree P 0 d = words (rankSix U) d := by
  have base : prime 0 (genericPoint P) ∈ degree P 0 0 :=
    ⟨_,Low.single_hom (k:=0) (by rw [Nat.cast_zero]; exact Curve.generic_height),rfl⟩
  have gu := a.quotient_whitney.graded
  have gq : words (quotientChern U) d ≤ degree P 0 d := by
    refine (AddSubgroup.closure_le _).mpr ?_
    intro x hx
    change Word (quotientChern U) d x at hx
    induction hx with
    | unit => exact base
    | mul i hi w ih =>
      refine inverse_closed (degree P 0) ?_ _ _ _ ih
      intro j pos le n z hz
      have e := gu j n z hz
      rwa [rankSix,if_neg pos.ne',if_pos le] at e
  have changeBasis : words (quotientChern U) d ≤ words (rankSix U) d := by
    clear gq
    refine (AddSubgroup.closure_le _).mpr ?_
    intro x hx
    change Word (quotientChern U) d x at hx
    induction hx with
    | unit => exact AddSubgroup.subset_closure Word.unit
    | mul i hi w ih =>
      refine inverse_closed (words (rankSix U)) ?_ _ _ _ ih
      intro j pos le n z hz
      have e := Frame.mul_mem (rankSix U) j pos hz
      rw [show rankSix U j = U j by rw [rankSix,if_neg pos.ne',if_pos le]] at e
      exact e
  refine ⟨le_antisymm (a.quotient_generation d) gq,
    le_antisymm ((a.quotient_generation d).trans changeBasis) ((AddSubgroup.closure_le _).mpr ?_)⟩
  clear gq changeBasis
  intro x hx
  change Word (rankSix U) d x at hx
  induction hx with
  | unit => exact base
  | mul i hi w ih => exact gu _ _ _ ih

variable [LocallyOfFiniteType p] [QuasiCompact p]

theorem ogr_chow (t : Taut D) (laws : Laws D (rankSix U) (quotientChern U)) (d : ℕ) :
    degree P 0 d = words (quotientChern U) d ∧
    degree P 0 d = words (rankSix U) d ∧
    chow P d = (words (quotientChern U) d).map (reduce 8) ∧
    chow P d = (words (rankSix U) d).map (reduce 8) := by
  obtain ⟨_,_,_,-,-,-,-,a,-⟩ := assemble t laws 15 le_rfl
  obtain ⟨hq,hu⟩ := a.graded_generation d
  have red : chow P d = (degree P 0 d).map (reduce 8) := by
    rw [Low.chow_eq p d]
    apply le_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨cl 0 z,⟨z,hz,rfl⟩,rfl⟩
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,rfl⟩
  exact ⟨hq,hu,by rw [red,hq],by rw [red,hu]⟩

#print axioms ogr_chow
end H4.Generic.Cycles.Diagonal
end
