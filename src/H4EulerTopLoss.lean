import H4EulerTopIncidence
import H4EulerAxisFamily
import H4CommonTower

/-!
# 終端で使う同一の補正類

等方直線を含む入射類を補正群に持ち上げた v² 倍を取る。
有限分裂体の試験でも共通複素模型の試験でも、その読みは (0,0,4) になる。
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
open H4.Work.T10 H4.Work.T10.Family H4.LM.BaseChange H4.Initial
open H4.Orthogonal H4.Orthogonal.BigCell Kap15
variable {F : Type} [Field F] (f : K₀ →+* F) (v : V → F)
local notation "theory" => @D5.terms @D5.allModels
attribute [local instance] noethStage stageIntegral rootsChar

theorem loss_element :
    ∃ w : Family.M₂ theory f, ∀ {T : Scheme.{0}} (b : Direct.Tests T)
      (r : CH (model f) 8 →+ CH T 8),
      Direct.after b r w.val = (0,0,4 * Direct.read b 8 (r (reduce 8 (incidence f v)))) := by
  have mem : reduce 8 (incidence f v) ∈ Corrected.chow (model f) 8 := by
    apply (Low.chow_eq (Family.proj f) 8).ge
    exact ⟨_,part_homogeneous 8 (components (locus f v)),rfl⟩
  let t := theory f
  obtain ⟨x,hx⟩ := (reduction t).surjective (resolve f) 8 ⟨_,mem⟩
  change x.val.1 = reduce 8 (incidence f v) at hx
  let D := corrected t
  let w : D.M 2 := ⟨D.v (D.v x.val),D.v_mem 2 (D.v_mem 5 x.property)⟩
  refine ⟨(identify t).symm w,?_⟩
  intro T b r
  change Direct.probe b (restrictAll r (timesV _ (timesV _ x.val))) = _
  rw [restrict_v,restrict_v,Direct.probe_square]
  change (0,0,4 * Direct.read b 8 (r x.val.1)) = _
  rw [hx]

def loss : Family.M₂ theory f := (loss_element f v).choose

theorem loss_split (hv : v ≠ 0) (iso : Diag (coeff f) v = 0) :
    Direct.after (splitTests f) (restriction f 8) (loss f v).val = (0,0,4) := by
  obtain ⟨e,h⟩ := aimed f v hv iso
  have pair : (2:ℤ) • splitIncidence f e = (2:ℤ) • (splitTests f).word 8 := by
    rw [← Ground.AxisCut.family_chern f e]
    exact (generator_scale _ (split_even f) 8).symm
  rw [loss,(loss_element f v).choose_spec,restriction8,mod8_reduce,restrict_incidence f v e h,
    read_of_twice (splitTests f) 8 8 _ pair,if_pos rfl,mul_one]

theorem loss_common (hv : v ≠ 0) (iso : Diag (coeff f) v = 0)
    {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ} (h : σ.comp f = H4.CommonField.root τ) :
    H4.CommonField.raw theory (topTests τ) h (loss f v) = (0,0,4) := by
  have ne : σ ∘ v ≠ 0 := fun e => hv (funext fun i => σ.injective
    ((congrFun e i).trans (map_zero σ).symm))
  have hq : Diag (coeff (H4.CommonField.root τ)) (σ ∘ v) = 0 := by
    rw [show coeff (H4.CommonField.root τ) = σ ∘ coeff f by rw [← h]; rfl,extend_diag,iso,map_zero]
  rw [H4.CommonField.raw,loss,(loss_element f v).choose_spec,toTarget_incidence,
    top_incidence τ _ ne hq,if_pos rfl,mul_one]

#print axioms loss_element
#print axioms loss_split
#print axioms loss_common

end H4.Stacks433.Eighth.ComplexModel
end
