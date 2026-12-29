import H4TowerDeltaDouble
import H4TowerOntoTen

/-! # 16・14・12・10 変数の旗上での補正の核 -/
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


open Kaplansky
open H4.Generic.Cycles.Low


variable {b : Fin 16 → F} [Fact (∀ t : Rat14 F, t ^ 2 ≠ rad b + 0*t)]
  {g : Quad b →+* E}
local notation "flagMap" => (g.comp (algebraMap F (Quad b)))
local notation "flagBase" => (RingHom.comp flagMap f)
local notation "quadBase" => (RingHom.comp (algebraMap F (Quad b)) f)

/-- 実際の旗の四段を一度に扱い、同じ補正類の差を取る。 -/
theorem split_four (path : ChartPath F E flagMap [16,14,12,10])
    (y : Family.M₂ (@D5.terms @D5.allModels) flagBase) :
    ∃ (x : Family.M₂ (@D5.terms @D5.allModels) f)
      (z : Family.M₂ (@D5.terms @D5.allModels) flagBase),
      z.val.1 = 0 ∧ y.val = restrictAll (baseRes f flagMap 8) x.val + z.val :=
  split_over (f:=f) (g:=flagMap)
    (H4.Tower.onto_ten_path path (by intro i hi; simp at hi; omega) 8) y

/-- 一般ファイバーと旗で必要な二つの総和を同時に判定する。
旗では一般ファイバー上の補正類を制限し、その差だけを調べる。 -/
theorem tests_four (hist : Reached F f) (hb : Aniso b)
    (tail : ChartPath (Quad b) E g [14,12,10]) :
    ((∀ y : Family.M₂ (@D5.terms @D5.allModels) quadBase,
      reading quadBase 8 y.val.2.2 + 4 * reading quadBase 1 y.val.1 = 0) ∧
     (∀ w : Family.M₂ (@D5.terms @D5.allModels) (g.comp quadBase),
      2 * reading (g.comp quadBase) 8 w.val.2.2 = 0)) ↔
    (Initial ∧ ¬ Failure quadBase) ∧
      (∀ z : Family.M₂ (@D5.terms @D5.allModels) (g.comp quadBase), z.val.1 = 0 →
        ∀ u, reduce 8 u = z.val.2.2 → (128:ℤ) ∣ adjusted (g.comp quadBase) u) := by
  have eq := sum_iff (Reached.extend hist b hb)
  have step := double_iff (f:=quadBase) (g:=g)
    (H4.Tower.onto_ten_path tail (by intro i hi; simp at hi; omega) 8)
  constructor
  · rintro ⟨quad,flag⟩
    exact ⟨eq.mp quad,(step.mp flag).2⟩
  rintro ⟨good,ker⟩
  have quad := eq.mpr good
  refine ⟨quad,step.mpr ⟨?_,ker⟩⟩
  intro y
  have cancel : ∀ u v : ZMod 8, u + 4 * v = 0 → 2 * u = 0 := by decide
  exact cancel _ _ (quad y)

#check split_four
#check tests_four
#print axioms split_four
#print axioms tests_four
end H4.Stacks433.TowerDelta
end
