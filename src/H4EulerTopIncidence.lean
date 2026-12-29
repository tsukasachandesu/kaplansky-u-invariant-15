import H4EulerAxisClass
import H4EulerTopReadings
import H4CommonIncidence

/-!
# 共通模型での終端の検出

入射類と第八列の 2 倍が整数 Chow 群で一致する。
整数値写像で評価してから 2 を消去し、最後に法 8 に落とす。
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
open H4.FlagTests Kap15

theorem read_of_twice {T : Scheme.{0}} (b : Direct.Tests T) (i j : Fin 20)
    (x : CH T 0) (h : (2:ℤ) • x = (2:ℤ) • b.word j) :
    Direct.read b i (reduce 8 x) = if i = j then 1 else 0 := by
  have e (D : CH T 0 →+ ℤ) : D x = D (b.word j) := by
    have z := congrArg D h
    rw [map_zsmul,map_zsmul,two_zsmul,two_zsmul] at z
    omega
  rw [← Direct.read_col b,Direct.read,Direct.col,modEight_reduce,modEight_reduce,e]

theorem twice_incidence (v : V → ℂ) (hv : v ≠ 0)
    (iso : Diag (coeff (H4.CommonField.root τ)) v = 0) :
    (2:ℤ) • incidence (H4.CommonField.root τ) v = (2:ℤ) • (topTests τ).word 8 := by
  rw [← Ground.AxisCut.closed_eighth_class _ _ hv iso]
  have h := top_scale τ 8
  rw [actual_word] at h
  exact h

/-- 任意の非零等方ベクトルについて全 20 行で第八列と一致する。 -/
theorem top_incidence (v : V → ℂ) (hv : v ≠ 0)
    (iso : Diag (coeff (H4.CommonField.root τ)) v = 0) (i : Fin 20) :
    Direct.read (topTests τ) i (reduce 8 (incidence (H4.CommonField.root τ) v)) =
      if i = 8 then 1 else 0 :=
  read_of_twice (topTests τ) i 8 _ (twice_incidence τ v hv iso)

theorem top_detects : CommonField.detects (topTests τ) := by
  intro v hv iso
  rw [top_incidence τ v hv iso,if_pos rfl,mul_one]

open H4.Work.T10 H4.Work.T10.Family

theorem split_incidence {F : Type} [Field F] (f : K₀ →+* F) :
    let g := (Family.inclusion f).comp f
    ∀ v : V → fieldOfRoots f, v ≠ 0 → Diag (coeff g) v = 0 → ∀ i : Fin 20,
      Direct.read (splitTests f) i (reduce 8 (incidence g v)) = if i = 8 then 1 else 0 := by
  intro g v hv iso i
  apply read_of_twice _ _ _ _
  rw [← Ground.AxisCut.split_eighth_class f v hv iso]
  exact (generator_scale g (split_even f) 8).symm

#print axioms twice_incidence
#print axioms top_incidence
#print axioms top_detects
#print axioms split_incidence

end H4.Stacks433.Eighth.ComplexModel
end
