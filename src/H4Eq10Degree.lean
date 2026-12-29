import H4EulerSpreadDimension
import H4Coordinates

/-! # 二次超曲面の関数体の超越次数 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.LM H4.Stacks433.EulerGeometry
open Kap15 H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
variable {E : Type} [Field E]
open ResidueHeight

theorem chart_degree {m : ℕ} (s : Fin (m+3) → k)
    [Fact (∀ t : ChartFrac k m, t^2 ≠ radicand s + 0*t)] :
    (tr (Spec.map (CommRingCat.ofHom (algebraMap k (Chart s))))).toNat = m+1 := by
  rw [tr,Spec.preimage_map]
  change (Algebra.trdeg k (Chart s)).toNat = _
  have := IsLocalization.isAlgebraic (ChartFrac k m) (nonZeroDivisors (ChartPoly k m))
  rw [← trdeg_add_eq k (ChartFrac k m) (A:=Chart s),
    trdeg_eq_zero (R:=ChartFrac k m) (A:=Chart s),add_zero,
    ← trdeg_add_eq k (ChartPoly k m) (A:=ChartFrac k m),
    trdeg_eq_zero (R:=ChartPoly k m) (A:=ChartFrac k m),add_zero,
    MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype,Cardinal.lift_id,Cardinal.toNat_natCast,Fintype.card_fin]

#print axioms chart_degree
end H4.Stacks433.Eq10
end
