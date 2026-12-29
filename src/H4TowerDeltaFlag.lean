import H4TowerDeltaInitial
import H4TowerScalarCuts
import H4TowerScalarDescent

/-! # 従来の総和での旗と v 倍を整数次数に帰着する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}


open H4.Work.T09.Direct Kaplansky TowerNine
variable {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ}
variable (h : σ.comp f = H4.CommonField.root τ)
local notation "deltaTerms" => D5.terms @D5.allModels f

private theorem lifts {P : CH (model f) 8 → Prop} {Q : CH (model f) 0 → Prop}
    (e : ∀ z, P (reduce 8 z) ↔ Q z) (x : CH (model f) 8) :
    P x ↔ ∀ z, reduce 8 z = x → Q z := by
  constructor
  · rintro p z rfl
    exact (e z).mp p
  intro a
  obtain ⟨z,hz⟩ := reduce_surjective 8 x
  rw [← hz,e]
  exact a z hz

theorem old_flag (hi : IndexBound F 3 (EvenAlg (Kap15.coeff f))) :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) f, 2 * TowerScalar.value h x.val = 0) ↔
    (∀ a : Source (proj f), Corrected.codim a = 2 →
      ∀ z, reduce 8 z = (deltaTerms a).2 → (128:ℤ) ∣ adjusted f z) ∧
    (∀ a : Source (proj f), Corrected.codim a = 5 →
      ∀ z, reduce 8 z = (deltaTerms a).1 → (64:ℤ) ∣ Rational.slice f z) := by
  rw [TowerScalar.flag_iff]
  simp only [test_eq h]
  exact and_congr
    (forall_congr' fun a => forall_congr' fun _ =>
      lifts (P:=fun x => 2 * reading f 8 x = 0) (Q:=fun z => (128:ℤ) ∣ adjusted f z) (twice_row f) _)
    (forall_congr' fun a => forall_congr' fun _ =>
      lifts (P:=fun x => 4 * reading f 8 x = 0) (Q:=fun z => (64:ℤ) ∣ Rational.slice f z) (four_row f hi) _)

/-- 到達体で vM⁵ の消滅を調べる時は Q₈ 付きの補正は不要。 -/
theorem tail (hist : Reached F f) (y : Carrier (model f)) (z : CH (model f) 0)
    (hz : reduce 8 z = y.2.1) :
    TowerScalar.value h (timesV _ y) = 0 ↔ (128:ℤ) ∣ Rational.slice f z := by
  rw [TowerScalar.value_v,test_eq h,← hz,neg_mul,neg_eq_zero,twice_criterion hist]

/-- 元の核上の二次補正と、通常成分上の写像と五重交点の比較。 -/
theorem kernel_iff (hist : Reached F f) :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) f, x.val.1 = 0 →
      TowerScalar.test h 8 x.val.2.2 = 0) ↔
    (∃ ψ : CH (model f) 8 →+ ZMod 8, ∀ a : Source (proj f), Corrected.codim a = 2 →
       ψ (a.degree • prime 8 a.image) = reading f 8 (deltaTerms a).2) ∧
    (∀ γ ∈ (corrected deltaTerms).M 5,
      ∀ z, reduce 8 z = γ.2.1 → (128:ℤ) ∣ Rational.slice f z) := by
  have e := TowerScalar.kernel_iff_descent h 1
  simp only [one_mul,mul_one,test_eq h] at e
  simp only [test_eq h]
  rw [e]
  exact and_congr Iff.rfl (forall_congr' fun γ => forall_congr' fun _ =>
    lifts (P:=fun x => 2 * reading f 8 x = 0) (Q:=fun z => (128:ℤ) ∣ Rational.slice f z) (twice_criterion hist) _)

#check old_flag
#check kernel_iff
#print axioms old_flag
#print axioms tail
#print axioms kernel_iff
end H4.Stacks433.TowerDelta
end
