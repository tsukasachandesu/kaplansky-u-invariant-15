import H4EulerQuadratic

/-!
# 接束の射影化の比較を二次項に適用する
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {k : Type} [Field k] [CharZero k] {Y : Scheme.{0}} (q : Y ⟶ Spec (.of k))
    [Smooth q] [AlgebraicGeometry.IsNoetherian Y]

variable (m : ℤ)

def operatorsAt : Subring (AddMonoid.End (CH Y m)) :=
  Subring.closure {z | ∃ (A : Source q) (_ : Smooth A.f) (_ : GeometricallyIntegral A.f)
    (L : Line A.Y) (i : ℕ), z = momAt m A L i}

theorem operators_commute_at : IsMulCommutative (operatorsAt q m) := by
  apply Subring.isMulCommutative_closure
  rintro _ ⟨A,_,_,l,i,rfl⟩ _ ⟨B,_,_,h,j,rfl⟩
  exact moments_commute m A B l h i j

theorem series_mem_at (A : Source q) [Smooth A.f] [GeometricallyIntegral A.f] (L : Line A.Y)
    (n i : ℕ) : seriesAt m A L n i ∈ operatorsAt q m :=
  Subring.subset_closure ⟨A,inferInstance,inferInstance,L,n+i,rfl⟩

abbrev operators := operatorsAt q 8

theorem operators_commute : IsMulCommutative (operators q) := operators_commute_at q 8

theorem series_mem [QuasiCompact q] (A : Source q) [Smooth A.f] [GeometricallyIntegral A.f] (L : Line A.Y)
    (n i : ℕ) : series A L n i ∈ operators q :=
  series_mem_at q 8 A L n i
end

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)
variable (W : Source p) (V : Source (W.f ≫ₘ p)) [Smooth V.f] [GeometricallyIntegral V.f]
    (l : Line V.Y) (r : ℕ)

abbrev relativeSeries (j : ℕ) := twisted r (c₁ V 8 l) (fiberSeries W V l r) j

abbrev fromBase := pulledCap (W:=W) (Y:=composite W V) V.f rfl projections M

theorem cap_pair (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r) :
    let s := relativeSeries W V l r
    let a : ℕ → AddMonoid.End (CH V.Y 8) := fromBase M W V
    let d : ℕ → AddMonoid.End (CH V.Y 8) := cap M projections (composite W V)
    Todd.t2 d =
      Todd.t2 a + Todd.t a * (-Todd.t s) + (4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s) := by
  let Y := composite W V
  let q := Y.f ≫ₘ p
  have := source_noetherian p Y
  have := source_noetherian _ V
  let D := (M Y).1
  let T := (M Y).2
  let A := projectivize (W.f ≫ₘ p) q V.f Y.qp
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  let u := pullback.snd V.f V.f
  let L := l.pull u
  let H := difference L (l.pull R.f)
  have sq : IsPullback u R.f V.f V.f := (IsPullback.of_hasPullback V.f V.f).flip
  have eq : (V.f ≫ₘ W.f ≫ₘ p) = q := (Category.assoc ..).symm
  have fR := c.base_change_line q sq
  have z : series R H r 0 = 1 := DFunLike.ext _ _ (twist_normalized R Y.qp L l fR).2
  have sh : series R H r = relativeSeries W V l r := by
    have h : series R H r = twisted r (first l Y.qp 8) (series R L r) :=
      funext (twist R Y.qp L l fR)
    rw [same_first Y.qp V.qp] at h
    exact h
  have prod : seg D = whitneySum (seg A) (series R H r) :=
    seg_product (R:=R) (u:=u) Y.qp eq c D A sq
  have back : fromBase M W V = A7.relativeSeries (seg A) (seg T) := by
    rw [fromBase,A7.pulled_relative,seg_moved M (W:=W) (Y:=Y) V.f rfl A]
    rfl
  have := operators_commute q
  have res := relative_pair_in (operators q) (seg A) (series R H r) (seg T)
    (seg_zero A) z (seg_zero T)
    (series_mem q _ _ _) (series_mem q _ _ _) (series_mem q _ _ _)
  rw [← prod,← back,sh] at res
  exact res

end H4.Stacks433.EulerGeometry
