import H4EulerPolarColumns
import H4EulerInitialReadings

/-!
# 初期値の六式を法 4 の二式と法 2 の四式にする

共通模型で選んだ整数の半分を使う。第八冪と二因子積は表に足さない。
第 0、1、2、8 行で合わせて十四個の値だけを使う。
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

variable {τ : Symmetric.F →+* ℂ} (b : Direct.Tests (Target τ))


/-- cᵏeⱼ の i 行目。eⱼ は整数 Chow 群で選んでから法 8 に落とす。 -/
def singleRead (w : Halves (H4.CommonField.root τ)) (i : Fin 20) (k j : ℕ) : ZMod 8 :=
  Direct.read b i ((q₈ (H4.CommonField.root τ) 1 ^ k) (ordinary₈ (H4.CommonField.root τ) w j))

theorem single_read (w : Halves (H4.CommonField.root τ)) (i : Fin 20) (k j : ℕ) (hj : 1 ≤ j) :
    readWord b i (List.replicate k 0 ++ [j]) = 2 * singleRead b w i k (j+1) := by
  rw [readWord,actual_column,double₈ (H4.CommonField.root τ) w _ (by omega),map_zsmul,map_zsmul,two_zsmul,two_mul]
  rfl

def pairRead (w : Halves (H4.CommonField.root τ)) : ZMod 8 :=
  singleRead b w 2 3 2 - singleRead b w 2 2 3 + singleRead b w 2 1 4 -
    5 * singleRead b w 2 0 5 - singleRead b w 0 0 2

def oddRead (w : Halves (H4.CommonField.root τ)) : ZMod 8 :=
  singleRead b w 8 5 3 + singleRead b w 8 3 5 + singleRead b w 8 1 7

def evenRead (w : Halves (H4.CommonField.root τ)) : ZMod 8 :=
  singleRead b w 8 4 4 + singleRead b w 8 2 6 + singleRead b w 8 0 8

def leftRead (w : Halves (H4.CommonField.root τ)) : ZMod 8 :=
  singleRead b w 8 1 7 + singleRead b w 8 3 5 + singleRead b w 8 2 6

def rightRead (w : Halves (H4.CommonField.root τ)) : ZMod 8 :=
  singleRead b w 8 3 5 + singleRead b w 8 5 3 + singleRead b w 8 4 4

theorem pair_row (w : Halves (H4.CommonField.root τ)) :
    2 * (entry b 2 6 - entry b 2 5 + entry b 2 3 - 5*entry b 2 2 - entry b 0 0) =
      4 * pairRead b w := by
  have e6 : entry b 2 6 = 2 * singleRead b w 2 3 2 := single_read b w 2 3 1 le_rfl
  have e5 : entry b 2 5 = 2 * singleRead b w 2 2 3 := single_read b w 2 2 2 (by decide)
  have e3 : entry b 2 3 = 2 * singleRead b w 2 1 4 := single_read b w 2 1 3 (by decide)
  have e2 : entry b 2 2 = 2 * singleRead b w 2 0 5 := single_read b w 2 0 4 (by decide)
  have e0 : entry b 0 0 = 2 * singleRead b w 0 0 2 := single_read b w 0 0 1 le_rfl
  rw [e6,e5,e3,e2,e0,pairRead]
  ring

theorem three_rows (w : Halves (H4.CommonField.root τ)) :
    powerEntry b + 4 * entry b 1 1 = 2 * (oddRead b w + 2 * (evenRead b w + entry b 1 1)) ∧
    2 * rowA b = 4 * leftRead b w ∧ 2 * rowB b = 4 * rightRead b w := by
  have e19 : entry b 8 19 = 2 * singleRead b w 8 5 3 := single_read b w 8 5 2 (by decide)
  have e17 : entry b 8 17 = 2 * singleRead b w 8 4 4 := single_read b w 8 4 3 (by decide)
  have e15 : entry b 8 15 = 2 * singleRead b w 8 3 5 := single_read b w 8 3 4 (by decide)
  have e12 : entry b 8 12 = 2 * singleRead b w 8 2 6 := single_read b w 8 2 5 (by decide)
  have e9 : entry b 8 9 = 2 * singleRead b w 8 1 7 := single_read b w 8 1 6 (by decide)
  have e8 : entry b 8 8 = 2 * singleRead b w 8 0 8 := single_read b w 8 0 7 (by decide)
  rw [powerEntry,read_eighth,rowA,rowB,e19,e17,e15,e12,e9,e8]
  unfold oddRead evenRead leftRead rightRead
  exact ⟨by ring,by ring,by ring⟩

#print axioms pair_row
#print axioms three_rows

def residueRows (w : Halves (H4.CommonField.root τ)) : Prop :=
  (entry b 0 1).val % 4 = 0 ∧
  (entry b 2 7).val % 2 = 0 ∧
  (pairRead b w).val % 2 = 0 ∧
  (oddRead b w + 2 * (evenRead b w + entry b 1 1)).val % 4 = 0 ∧
  (leftRead b w).val % 2 = 0 ∧ (rightRead b w).val % 2 = 0

theorem rows_residue (w : Halves (H4.CommonField.root τ)) : readings b ↔ residueRows b w := by
  obtain ⟨p,l,r⟩ := three_rows b w
  rw [readings,pair_row b w,p,l,r,residueRows]
  have two : ∀ z : ZMod 8, 2*z = 0 ↔ z.val%4 = 0 := by decide
  have four : ∀ z : ZMod 8, 4*z = 0 ↔ z.val%2 = 0 := by decide
  simp only [two,four]

theorem independent_rows (u v : Halves (H4.CommonField.root τ)) :
    residueRows b u ↔ residueRows b v := by rw [← rows_residue,← rows_residue]

theorem residue_seed :
    representatives ≤ seedGroup.comap (Direct.after b (fromGeneric τ 8)) ↔
      residueRows b (closedHalves (H4.CommonField.root τ)) :=
  (seed_iff b).trans (rows_residue b _)

open H4.Work.T10 H4.Work.T10.Family Kap15

/-- 初期体の補正群に対する判定。試験束による列の実現は前提に入れない。 -/
theorem residue_criterion :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) (RingHom.id K₀),
      H4.CommonField.raw (@D5.terms @D5.allModels) b (σ:=H4.CommonField.root τ) rfl x ∈ seedGroup) ↔
      residueRows b (closedHalves (H4.CommonField.root τ)) ∧
      ∀ x ∈ (Ground.group (RingHom.id K₀)).M 2, Initial.h 8 x.1 = 0 →
        (Direct.read b 2 (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8 x.2.1)).val % 4 = 0 ∧
        Direct.read b 8 (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8 x.2.2) = 0 := by
  rw [initial_criterion,rows_residue b (closedHalves (H4.CommonField.root τ))]
  have two : ∀ z : ZMod 8, 2*z = 0 ↔ z.val%4 = 0 := by decide
  simp only [two]

#print axioms rows_residue
#print axioms independent_rows
#print axioms residue_seed
#print axioms residue_criterion

end H4.Stacks433.Eighth.ComplexModel
end
