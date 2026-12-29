import H4EulerTopLoss
import H4Work09GrCongruences

/-! # 塔の帰納で必要な一つの合同式
初期表と補正項は変更しない。分裂した類全体で定義できる加法写像を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.LM.BaseChange H4.Work.T09 H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Work.T10 H4.Work.T10.Family H4.Work.T17 H4.CommonField
open H4.Stacks433.Eighth.ComplexModel
namespace H4.Stacks433.TowerScalar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
attribute [local instance] noethStage stageIntegral
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}
    {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ} {ρ : E →+* ℂ}

variable (h : σ.comp f = H4.CommonField.root τ)

/-- 既存の交点表の第 i 行。 -/
def test (i : Fin 20) : CH (model f) 8 →+ ZMod 8 :=
  (Direct.read (topTests τ) i).comp (toTarget h 8)

/-- Z + 4D は次数付き Chow 群の商を取った後にも加法的。 -/
def value : Carrier (model f) →+ ZMod 8 where
  toFun x := test h 8 x.2.2 + 4 * test h 1 x.1
  map_zero' := by simp
  map_add' x y := by simp only [Prod.snd_add,Prod.fst_add,map_add,mul_add]; abel

theorem value_raw (x : Family.M₂ (@D5.terms @D5.allModels) f) :
    value h x.val = (obstruction (raw (@D5.terms @D5.allModels) (topTests τ) h x)).2.2 := by
  change _ = (obstruction (row (test h 0 x.val.1) (test h 1 x.val.1)
    (test h 2 x.val.2.1) (test h 8 x.val.2.2))).2.2
  rw [obstruction_row]
  rfl

theorem value_seed (x : Family.M₂ (@D5.terms @D5.allModels) f)
    (hx : raw (@D5.terms @D5.allModels) (topTests τ) h x ∈ seedGroup) : value h x.val = 0 := by
  rw [value_raw, (mem_seed_iff _).mp hx]
  rfl

theorem value_loss (v : V → F) (hv : v ≠ 0) (iso : Diag (coeff f) v = 0) :
    value h (loss f v).val = 4 := by
  rw [value_raw,loss_common f v hv iso h]
  change (0 : ZMod 8) + 0 + 4 = 4
  simp

/-- 終端では三行のうち総和だけで等方点を排除できる。 -/
theorem aniso_of_value (zero : ∀ x : Family.M₂ (@D5.terms @D5.allModels) f, value h x.val = 0) :
    Aniso (coeff f) := by
  intro v hv
  by_contra hn
  have iso : Diag (coeff f) v = 0 := by
    simpa only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,_root_.sq] using hv
  exact (by decide : (4 : ZMod 8) ≠ 0) ((value_loss h v hn iso).symm.trans (zero _))

theorem value_v (x : Carrier (model f)) :
    value h (timesV _ x) = -2 * test h 8 x.2.1 := by
  change test h 8 ((-2 : ℤ) • x.2.1) + 4 * test h 1 0 = _
  simp [map_zsmul,zsmul_eq_mul]

theorem value_square (x : Carrier (model f)) :
    value h (timesV _ (timesV _ x)) = 4 * test h 8 x.1 := by
  rw [Truncated.square]
  change test h 8 ((4 : ℤ) • x.1) + 4 * test h 1 0 = _
  simp [map_zsmul,zsmul_eq_mul]

theorem twice_value (x : Carrier (model f)) :
    2 * value h x = 2 * test h 8 x.2.2 := by
  change 2 * (_ + 4 * test h 1 x.1) = _
  rw [mul_add, ← mul_assoc, show (2:ZMod 8)*4 = 0 by decide, zero_mul, add_zero]

theorem value_base (g : F →+* E) (e : ρ.comp (g.comp f) = H4.CommonField.root τ) (x : Carrier (model f)) :
    value e (restrictAll (baseRes f g 8) x) = value (σ:=ρ.comp g) (f:=f) e x := by
  change Direct.read (topTests τ) 8 (toTarget e 8 (baseRes f g 8 x.2.2)) +
    4 * Direct.read (topTests τ) 1 (toTarget e 8 (baseRes f g 8 x.1)) = _
  rw [toTarget_comp,toTarget_comp]
  rfl

#check aniso_of_value
#print axioms value_seed
#print axioms value_loss
#print axioms aniso_of_value
#print axioms value_v
#print axioms value_square
#print axioms twice_value
#print axioms value_base
end H4.Stacks433.TowerScalar
end
