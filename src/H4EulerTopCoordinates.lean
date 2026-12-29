import H4EulerTopSplit
import H4EulerTopReadings
import H4CommonTower

/-! # 各段で有限体拡大を一つ使う座標と共通模型での座標の一致 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 220000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
open H4.Generic.Cycles.Frame H4.Work.T09 H4.Work.T09.Direct H4.Work.T17
open H4.Stacks433.Two H4.Stacks433.Two.Euler H4.Stacks433.Two.Universal
open H4.Work.FlagProbe.Plane H4.LM.Truncated
attribute [local instance] integral_model model_noetherian
open H4.Work.T09.GrNumbers H4.Work.T09.Seed H4.Work.T05.Weight
open H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers
open H4.Work.T10 H4.Work.T10.Family H4.LM.BaseChange H4.Initial
open H4.Orthogonal H4.Orthogonal.BigCell Kap15
variable {F : Type} [Field F] (f : K₀ →+* F)
local notation "theory" => @D5.terms @D5.allModels
attribute [local instance] noethStage stageIntegral rootsChar

def finiteProbe := Direct.after (splitTests f) (restriction f 8)

theorem finite_probe_natural {E : Type} [Field E] (σ : F →+* E) (x : Carrier (model f)) :
    finiteProbe (σ.comp f) (restrictAll (baseRes f σ 8) x) = finiteProbe f x :=
  split_after f σ x

theorem finite_probe_closed {a : K₀ →+* ℂ} {σ : F →+* ℂ} (h : σ.comp f = a)
    (x : Carrier (model f)) :
    Direct.after (closedTests a) (toTarget h 8) x = finiteProbe f x := by
  subst a
  exact after_closed f σ x

theorem raw_finite {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ}
    (h : σ.comp f = H4.CommonField.root τ) (x : Family.M₂ theory f) :
    H4.CommonField.raw theory (topTests τ) h x = finiteProbe f x.val :=
  finite_probe_closed f h x.val

/-- 異なる複素埋め込みを選んでも同じ三つの値を得る。 -/
theorem raw_independent {τ τ' : Symmetric.F →+* ℂ} {σ σ' : F →+* ℂ}
    (h : σ.comp f = H4.CommonField.root τ) (h' : σ'.comp f = H4.CommonField.root τ')
    (x : Family.M₂ theory f) :
    H4.CommonField.raw theory (topTests τ) h x =
      H4.CommonField.raw theory (topTests τ') h' x :=
  (raw_finite f h x).trans (raw_finite f h' x).symm

#print axioms finite_probe_natural
#print axioms raw_finite
#print axioms raw_independent

local notation "ι₀" => RingHom.id K₀

theorem finite_criterion :
    (∀ x : Family.M₂ theory ι₀, finiteProbe ι₀ x.val ∈ seedGroup) ↔
      ∀ x ∈ (Ground.group ι₀).M 2, Initial.h 8 x.1 = 0 →
        (Direct.read (splitTests ι₀) 2 (restriction ι₀ 8 x.2.1)).val % 4 = 0 ∧
        Direct.read (splitTests ι₀) 8 (restriction ι₀ 8 x.2.2) = 0 := by
  obtain ⟨τ⟩ := H4.CommonField.generic
  refine Iff.trans ?_ ((top_criterion τ).trans ?_)
  · refine forall_congr' fun x => ?_
    rw [raw_finite]
  refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun _ => ?_
  have eq (i : Fin 20) (y : CH (model ι₀) 8) :
      Direct.read (topTests τ) i (baseRes ι₀ (H4.CommonField.root τ) 8 y) =
        Direct.read (splitTests ι₀) i (restriction ι₀ 8 y) :=
    read_closed ι₀ (H4.CommonField.root τ) i y
  rw [eq,eq]

#print axioms finite_criterion

end H4.Stacks433.Eighth.ComplexModel
end
