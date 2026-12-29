import H4TowerDeltaChecks
import H4TowerDeltaFour

/-! # H4 の反例と四段の旗に必要な整数 -/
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
variable {F E : Type} [Field F] [Field E]


open Kaplansky
open H4.Generic.Cycles.Low
open H4.Work.T09.Direct TowerNine PointCut H4.Stacks433.EulerGeometry
attribute [local instance] IndexDegree.model_proper
variable {f : K₀ →+* F}
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2

theorem failure_checks (hist : Reached F f) : ¬ Failure f ↔ checks f 1 := by
  obtain ⟨τ⟩ := H4.CommonField.generic
  have := countableBase
  have := countableStage hist
  obtain ⟨σ,h⟩ := H4.CommonField.extend f (H4.CommonField.root τ)
  rw [fail_iff h hist,← kernel_checks]
  simp only [Int.cast_one,one_mul,← test_eq h]
  constructor
  · intro no y hy
    by_contra ne
    exact no (TowerScalar.kernel_four h y hy ne)
  rintro zero ⟨y,hy,e⟩
  exact (by decide : (4:ZMod 8) ≠ 0) (e.symm.trans (zero y hy))

/-- 第一成分の核を調べる必要があるのは整数条件の三種類だけである。 -/
theorem reached_checks (hist : Reached F f) :
    (∀ y : Family.M₂ (@D5.terms @D5.allModels) f,
      reading f 8 y.val.2.2 + 4 * reading f 1 y.val.1 = 0) ↔
    Initial ∧ checks f 1 := (sum_iff hist).trans (and_congr Iff.rfl (failure_checks hist))

theorem double_checks (f : K₀ →+* F) :
    (∀ z : Family.M₂ (@D5.terms @D5.allModels) f, z.val.1 = 0 →
      ∀ u, reduce 8 u = z.val.2.2 → (128:ℤ) ∣ adjusted f u) ↔ checks f 2 := by
  rw [← kernel_checks]
  simp only [Int.cast_ofNat]
  constructor
  · intro a z hz
    obtain ⟨u,eq⟩ := reduce_surjective 8 z.val.2.2
    rw [← eq,twice_row]
    exact a z hz u eq
  intro a z hz u eq
  rw [← twice_row,eq]
  exact a z hz

/-- 四段をまとめて直前の体に戻せば、一般ファイバーで結論を先取りしない。 -/
theorem flag_from_previous {g : F →+* E} (path : ChartPath F E g [16,14,12,10])
    (previous : ∀ y : Family.M₂ (@D5.terms @D5.allModels) f,
      reading f 8 y.val.2.2 + 4 * reading f 1 y.val.1 = 0) :
    (∀ w : Family.M₂ (@D5.terms @D5.allModels) (g.comp f),
      2 * reading (g.comp f) 8 w.val.2.2 = 0) ↔ checks (g.comp f) 2 := by
  have onto := H4.Tower.onto_ten_path (f:=f) path (by intro i hi; simp at hi; omega) 8
  have old (y : Family.M₂ (@D5.terms @D5.allModels) f) :
      2 * reading f 8 y.val.2.2 = 0 :=
    (by decide : ∀ u v : ZMod 8, u + 4*v = 0 → 2*u = 0) _ _ (previous y)
  rw [double_iff onto, double_checks]
  exact and_iff_right old

/-- 四段の旗の後半。F を一般ファイバーそのものに取って適用する。 -/
theorem four_checks {g : F →+* E} (hist : Reached F f)
    (tail : ChartPath F E g [14,12,10]) :
    ((∀ y : Family.M₂ (@D5.terms @D5.allModels) f,
        reading f 8 y.val.2.2 + 4 * reading f 1 y.val.1 = 0) ∧
     (∀ w : Family.M₂ (@D5.terms @D5.allModels) (g.comp f),
        2 * reading (g.comp f) 8 w.val.2.2 = 0)) ↔
    (Initial ∧ checks f 1) ∧ checks (g.comp f) 2 := by
  have onto := H4.Tower.onto_ten_path (f:=f) tail (by intro i hi; simp at hi; omega) 8
  rw [double_iff onto,double_checks]
  constructor
  · rintro ⟨a,_,c⟩
    exact ⟨(reached_checks hist).mp a,c⟩
  rintro ⟨a,c⟩
  have old := (reached_checks hist).mpr a
  exact ⟨old,fun y => (by decide : ∀ u v : ZMod 8, u + 4*v = 0 → 2*u = 0) _ _ (old y),c⟩

theorem number_obstruction (bad : ¬ H4) :
    ¬ Initial ∨
    ∃ (F : Type) (_ : Field F) (f : K₀ →+* F) (q : Fin 16 → F)
      (_ : Fact (∀ r : Rat14 F, r^2 ≠ rad q + 0*r)),
      Reached F f ∧ Aniso (Kap15.coeff f) ∧ Aniso q ∧ checks f 1 ∧
        ¬ checks ((algebraMap F (Quad q)).comp f) 1 := by
  rcases corrected_obstruction bad with h|⟨F,i,f,q,hn,hist,hf,hq,old,fail⟩
  · exact .inl h
  exact .inr ⟨F,i,f,q,hn,hist,hf,hq,((reached_checks hist).mp old).2,
    fun ok => (failure_checks (Reached.extend hist q hq)).mpr ok fail⟩

#check flag_from_previous
#print axioms flag_from_previous
#check number_obstruction
#check four_checks
#print axioms reached_checks
#print axioms number_obstruction
#print axioms four_checks
end H4.Stacks433.TowerDelta
end
