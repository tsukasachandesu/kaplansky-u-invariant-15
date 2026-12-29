import H4TwoOperators
import H4A7EtaleTop

/-! # 恒等射に対応する生成元の補正項の消滅 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Work.T06
open H4.Stacks433.A3 H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

/-- 余接束のどの射影化を用いても、エタール射の補正順像は二成分とも零。 -/
theorem terms_etale {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [CompactSpace P]
    (M : Models p) (W : Source p) [Etale W.f] :
    (chernData M).terms W = 0 := by
  obtain ⟨t,t₂⟩ := A7.etale_terms M W
  change Todd.t ((chernData M).cap W) = 0 at t
  change Todd.t2 ((chernData M).cap W) = 0 at t₂
  simp only [ChernData.terms,t,t₂,AddMonoidHom.zero_apply,map_zero]
  rfl

local notation "π₀" => IAS.genericMap Gr.π
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber :=
  H4.Generic.Cycles.Diagonal.noeth (IAS.genericMap Gr.π)

theorem unit_zero (a : Operators fiberTerms Q) (qp : H4.LM.QuasiProjective π₀) :
    (lifted a qp []).2 = 0 := by
  letI : Etale (baseSource qp).f := inferInstanceAs (Etale (𝟙 Gr.fiber))
  exact terms_etale D5.genericModels (baseSource qp)

#print axioms unit_zero
end H4.Stacks433.Two
end
