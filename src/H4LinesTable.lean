import H4LinesColumnRead
import H4LinesProductRead
import H4LinesScores

/-! # 旗と六直線での試験を商束の全分割で比較する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
open H4.Generic.Cycles.Frame H4.Work.T09 H4.Work.T09.Direct H4.Work.T17
open H4.Stacks433.Two H4.Stacks433.Two.Euler H4.Stacks433.Two.Universal
open H4.Work.FlagProbe.Plane H4.LM.Truncated
attribute [local instance] integral_model model_noetherian
open H4.Work.T09.GrNumbers H4.Work.T09.Seed H4.Work.T05.Weight
open H4.Stacks433.Two.Ground.Split

open H4.Stacks433.EulerGeometry
variable (τ : Symmetric.F →+* ℂ)
local notation "g" => H4.CommonField.root τ
local notation "Q₀" => quotientAt g 8
local notation "T₀" => topTests τ

open H4.Stacks433.EulerGeometry.Lines
open H4.Stacks433.EulerGeometry.Lines.Rays
open H4.LM.Corrected
set_option maxRecDepth 4096


def readAt (d : ℕ) (f : Fin 20 → ZMod 8) : Triple :=
  row (if d = 2 then f 0 else 0) (if d = 2 then f 1 else 0)
    (if d = 5 then f 2 else 0) (if d = 8 then f 8 else 0)

def surveyAt (d : ℕ) (f : List ℕ → ZMod 8) : Triple :=
  survey (if d = 2 then f else 0) (if d = 5 then f else 0) (if d = 8 then f else 0)

def counted (d : ℕ) (w : List ℕ) : Triple :=
  surveyAt d fun a => ↑(Vieta.count 6 a w)

def agrees (d : ℕ) (w : List ℕ) : Prop :=
  readAt d (fun i => readWord T₀ i w) = counted d w

theorem table_columns (j : Fin 20) :
    agrees τ (index j).1 (factors j) := by
  change readAt _ (fun i => entry T₀ i j) = _
  simp only [top_column]
  revert j
  decide +kernel

def otherWords : List (List ℕ) :=
  [[0,1,1],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1],[0,0,0,0,1,1],[0,0,1,1,1],[0,0,2,2],[0,1,1,2],[1,1,1,1],[1,1,3],[1,2,2],[3,3]]

theorem table_extra (w : List ℕ) (hw : w ∈ otherWords) :
    agrees τ (w.sum+w.length) w := by
  simp only [otherWords,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change row 0 0 (readWord T₀ 2 [0,1,1]) 0 = counted 5 [0,1,1]
    rw [read_one_pair τ]
    decide +kernel
  · change row 0 0 0 (powerEntry T₀) = counted 8 [0,0,0,0,0,0,0,0]
    rw [top_eighth τ]
    decide +kernel
  · change row 0 0 0 (readWord T₀ 8 [0,0,0,0,0,0,1]) = counted 8 [0,0,0,0,0,0,1]
    rw [read_six_two τ]
    decide +kernel
  · change row 0 0 0 (readWord T₀ 8 [0,0,0,0,1,1]) = counted 8 [0,0,0,0,1,1]
    rw [read_four_pair τ]
    decide +kernel
  · change row 0 0 0 (readWord T₀ 8 [0,0,1,1,1]) = counted 8 [0,0,1,1,1]
    rw [read_many τ 8 [0,0,1,1,1] (by decide)]
    decide +kernel
  · change row 0 0 0 (readWord T₀ 8 [0,0,2,2]) = counted 8 [0,0,2,2]
    rw [read_threes τ]
    decide +kernel
  · change row 0 0 0 (readWord T₀ 8 [0,1,1,2]) = counted 8 [0,1,1,2]
    rw [read_many τ 8 [0,1,1,2] (by decide)]
    decide +kernel
  · change row 0 0 0 (readWord T₀ 8 [1,1,1,1]) = counted 8 [1,1,1,1]
    rw [read_many τ 8 [1,1,1,1] (by decide)]
    decide +kernel
  · change row 0 0 0 (readWord T₀ 8 [1,1,3]) = counted 8 [1,1,3]
    rw [read_many τ 8 [1,1,3] (by decide)]
    decide +kernel
  · change row 0 0 0 (readWord T₀ 8 [1,2,2]) = counted 8 [1,2,2]
    rw [read_many τ 8 [1,2,2] (by decide)]
    decide +kernel
  · change row 0 0 0 (readWord T₀ 8 [3,3]) = counted 8 [3,3]
    rw [read_fours τ]
    decide +kernel

#check table_columns
#print axioms table_columns
#print axioms table_extra
end H4.Stacks433.Eighth.ComplexModel
end
