import H4EulerTopDual
import H4EulerResidueRows

/-!
# 初期値に現れる六式を複素模型上で証明する

共通模型の商束と正規化した交点数から作った整数試験を使う。
試験束の移動・比較や新たな直交関係を仮定しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
open H4.Generic.Cycles.Frame H4.Work.T09 H4.Work.T09.Direct H4.Work.T17
open H4.Stacks433.Two H4.Stacks433.Two.Euler H4.Stacks433.Two.Universal
open H4.Work.FlagProbe.Plane H4.LM.Truncated
attribute [local instance] integral_model model_noetherian
open H4.Work.T09.GrNumbers H4.Work.T09.Seed H4.Work.T05.Weight
open H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers
variable (τ : Symmetric.F →+* ℂ)

def topTests : Direct.Tests (Target τ) := closedTests (H4.CommonField.root τ)

theorem top_scale (j : Fin 20) :
    targetWord τ (factors j) = scale (factors j) • (topTests τ).word j := by
  rw [actual_word]
  exact (generator_scale _ (closed_even (H4.CommonField.root τ)) j).symm

theorem top_column (i j : Fin 20) :
    entry (topTests τ) i j = scale (factors j) • (if i = j then 1 else 0 : ZMod 8) := by
  rw [entry,readWord,top_scale,map_zsmul,map_zsmul,← Direct.read_col (topTests τ)]
  rfl

theorem top_eighth : powerEntry (topTests τ) = 4 := by
  rw [powerEntry,read_eighth]
  simp only [top_column]
  decide

theorem top_readings : readings (topTests τ) := by
  unfold readings rowA rowB
  simp only [top_eighth,top_column]
  decide

theorem top_seed :
    representatives ≤ seedGroup.comap (Direct.after (topTests τ) (fromGeneric τ 8)) :=
  (seed_iff _).mpr (top_readings τ)

theorem top_even : EvenReads (topTests τ) := even_of_rows _ (top_readings τ)

theorem top_rows (w : Halves (H4.CommonField.root τ)) : residueRows (topTests τ) w :=
  (rows_residue _ w).mp (top_readings τ)

open H4.Work.T10 H4.Work.T10.Family Kap15

/-- 切断積の生成部分に対する評価を終えた後の初期体の残る部分。 -/
theorem top_criterion :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) (RingHom.id K₀),
      H4.CommonField.raw (@D5.terms @D5.allModels) (topTests τ) (σ:=H4.CommonField.root τ) rfl x ∈
        seedGroup) ↔
      ∀ x ∈ (Ground.group (RingHom.id K₀)).M 2, Initial.h 8 x.1 = 0 →
        (Direct.read (topTests τ) 2 (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8 x.2.1)).val % 4 = 0 ∧
        Direct.read (topTests τ) 8 (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8 x.2.2) = 0 := by
  rw [residue_criterion,and_iff_right (top_rows τ _)]

#print axioms top_scale
#print axioms top_column
#print axioms top_eighth
#print axioms top_readings
#print axioms top_seed
#print axioms top_even
#print axioms top_rows
#print axioms top_criterion

end H4.Stacks433.Eighth.ComplexModel
end
