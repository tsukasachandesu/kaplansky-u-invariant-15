import H4Eq9Flag
import H4Eq9Model

/-! # 式 (9)　旗体の補正の消滅（入力は直前の体の帰納仮定だけ）

担当：Claude（`H4Eq9Split.md`）。模型項の偶性は pi の `H4.Stacks433.Eq9.model_even`。

`previous` は拡大前の帰納仮定。一般ファイバーや旗の消滅は仮定しない。
初期値からの全塔の消滅をこの一段だけで主張するものではない。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerDelta
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
attribute [local instance] noethStage stageIntegral rootsChar
open Kaplansky
open H4.Generic.Cycles.Low
open H4.Work.T09.Direct TowerNine PointCut H4.Stacks433.EulerGeometry
open H4.Stacks433.EightNine H4.Stacks433.Plane H4.Tower.Newton
open H4.CommonField.Eighth H4.Stacks433.Two H4.Stacks433.Two.Euler
attribute [local instance] IndexDegree.model_proper
variable {F : Type} [Field F] {f : K₀ →+* F} {t : Fin 16 → F}
  [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] {d : H4Index.Indices f t}

/-- 監査書 §4 の結論は `ModelEven` を与える。 -/
theorem model_even_holds : ModelEven :=
  fun _ _ g x => H4.Stacks433.Eq9.model_even g x

/-- 式 (9)：直前の体で式が成り立てば、旗体の補正は 2 倍で消える。 -/
theorem eq9_flag_closed (l : d.LastChart) (hist : Reached F f)
    (previous : ∀ y : Family.M₂ (@D5.terms @D5.allModels) f,
      reading f 8 y.val.2.2 + 4 * reading f 1 y.val.1 = 0) :
    ∀ w : Family.M₂ (@D5.terms @D5.allModels) (onFlag d),
      2 * reading (onFlag d) 8 w.val.2.2 = 0 :=
  eq9_flag_of_model model_even_holds l hist previous

/-- 同じ共通模型上の値で読んだ形。 -/
theorem eq9_flag_value (l : d.LastChart) (hist : Reached F f)
    (previous : ∀ y : Family.M₂ (@D5.terms @D5.allModels) f,
      reading f 8 y.val.2.2 + 4 * reading f 1 y.val.1 = 0)
    {τ : Symmetric.F →+* ℂ} {σ : d.L →+* ℂ}
    (h : σ.comp (onFlag d) = H4.CommonField.root τ)
    (w : Family.M₂ (@D5.terms @D5.allModels) (onFlag d)) :
    2 * TowerScalar.value h w.val = 0 := by
  rw [TowerScalar.twice_value, test_eq h]
  exact eq9_flag_closed l hist previous w

#check @eq9_flag_closed
#check @eq9_flag_value
#print axioms eq9_flag_closed
#print axioms eq9_flag_value
end H4.Stacks433.TowerDelta
end
