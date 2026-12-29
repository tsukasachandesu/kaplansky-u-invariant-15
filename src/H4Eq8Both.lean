import H4Eq8PencilDegree
import H4TowerEq8

/-! # 式 (8) — 一般ファイバーと四段の旗体

次数公式を拡大先の標準余接模型に適用する。三成分の差は一つの `γ` で表す。
旗体では経路のみを使い、一般ファイバーの平方根排除を別途要求しない。
-/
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
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option relaxedAutoImplicit false
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2 Kaplansky
open H4.Generic.Cycles.Low
open Kap15.LowFlag
open H4.LM.Corrected.Pencil.Deformation

theorem eq8_short (f : K₀ →+* F) : B.ShortTest (D5.terms @D5.allModels f) (resolve f) 2 := by
  have := charZero_stage f
  exact pencil_short 2 (resolve f)

theorem eq8_kernel_closed (f : K₀ →+* F) :
    let C := corrected (D5.terms @D5.allModels f)
    ∀ z : Family.M₂ (@D5.terms @D5.allModels) f,
      z.val.1 = 0 → ∃ γ : C.M 5, z.val = C.v γ.val :=
  eq8_kernel f (eq8_short f)

variable {f : K₀ →+* F}

/-- 一般ファイバー L = F(Q(s))。 -/
theorem eq8_sixteen_closed (q : Fin 16 → F) (hq : Aniso q)
    [Fact (∀ t : Rat14 F, t ^ 2 ≠ rad q + 0*t)] :
    let C := corrected (D5.terms @D5.allModels ((algebraMap F (Quad q)).comp f))
    ∀ y : Family.M₂ (@D5.terms @D5.allModels) ((algebraMap F (Quad q)).comp f),
      ∃ (x : Family.M₂ (@D5.terms @D5.allModels) f) (γ : C.M 5),
        y.val = restrictAll (baseRes f (algebraMap F (Quad q)) 8) x.val + C.v γ.val :=
  eq8_sixteen q hq (eq8_short ((algebraMap F (Quad q)).comp f))

variable {b : Fin 16 → F} [Fact (∀ t : Rat14 F, t ^ 2 ≠ rad b + 0*t)]
  {g : Quad b →+* E}
local notation "flagMap" => (g.comp (algebraMap F (Quad b)))
local notation "flagBase" => (RingHom.comp flagMap f)

omit [Fact (∀ t : Rat14 F, t ^ 2 ≠ rad b + 0*t)] in
/-- 旗体 K = F(Fl(1,2,3,4;s))。16・14・12・10 変数の四段を一度に扱う。 -/
theorem eq8_four_closed (path : ChartPath F E flagMap [16,14,12,10]) :
    let C := corrected (D5.terms @D5.allModels flagBase)
    ∀ y : Family.M₂ (@D5.terms @D5.allModels) flagBase,
      ∃ (x : Family.M₂ (@D5.terms @D5.allModels) f) (γ : C.M 5),
        y.val = restrictAll (baseRes f flagMap 8) x.val + C.v γ.val :=
  eq8_four path (eq8_short flagBase)

#check @eq8_short
#check @eq8_kernel_closed
#check @eq8_sixteen_closed
#check @eq8_four_closed
#print axioms eq8_short
#print axioms eq8_kernel_closed
#print axioms eq8_sixteen_closed
#print axioms eq8_four_closed
end H4.Stacks433.TowerDelta
end
