import H4EulerChern

/-!
# 中間の底を持つ射影束の全 Chern 作用と二つの補正項

W 上の源 V を P 上の源とみなす。相対 Euler 列の 6 次までの全係数を求め、
H4 の二つの Todd 補正を取り出す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open Cotangent
variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (m : ℤ)
    (W : Source p) (V : Source (W.f ≫ₘ p)) (l : Line V.Y)
    {r : ℕ} (c : Fiber.Charts (W.f ≫ₘ p) V.f (frames l) r)

abbrev fiberAt [Smooth V.f] [GeometricallyIntegral V.f] (r : ℕ) :=
  let Y := composite W V
  letI := source_noetherian p Y
  let R := changed (W:=W) (Y:=Y) V.f rfl V
  seriesAt m R (l.pull (pullback.snd V.f V.f)) r

abbrev verticalAt [Smooth V.f] [GeometricallyIntegral V.f] (r : ℕ) :=
  letI := source_noetherian p W
  twisted r (c₁ V m l) (fiberAt m W V l r)

abbrev baseAt [Smooth V.f] [GeometricallyIntegral V.f] :=
  tangentAlong m W (composite W V) V.f

include c in
theorem total_terms :
    letI := c.smooth
    letI := c.integral
    let d : ℕ → AddMonoid.End (CH V.Y m) := tangentAt (composite W V) m
    let a : ℕ → AddMonoid.End (CH V.Y m) := baseAt m W V
    let s := verticalAt m W V l r
    (∀ n, n ≤ 6 → d n = whitneySum (Todd.virtual (fun _ => 0) s) a n) ∧
      Todd.t d = Todd.t a + -Todd.t s ∧
      Todd.t2 d = Todd.t2 a + Todd.t a * (-Todd.t s) + (4 * Todd.t s ^ 2 - 7 * Todd.pairCubes s) := by
  have := c.smooth
  have := c.integral
  have := source_noetherian p W
  have := source_noetherian _ V
  let M := Cotangent.models p
  let Y := composite W V
  let q := Y.f ≫ₘ p
  have := source_noetherian p Y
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
  have z : seriesAt m R H r 0 = 1 :=
    DFunLike.ext _ _ (twist_normalized_at m R Y.qp L l fR).2
  have sh : seriesAt m R H r = verticalAt m W V l r := by
    have h : seriesAt m R H r = twisted r (first l Y.qp m) (seriesAt m R L r) :=
      funext (twist_at m R Y.qp L l fR)
    rw [same_first_at m Y.qp V.qp] at h
    exact h
  have prod := seg_identity_at m (R:=R) (u:=u) Y.qp eq c D A sq
  have mul := (multiplicative (segAt m A) (seriesAt m R H r) (seg_zero_at m A) z
    (series_commute_at m _ _ _ _ _ _) (series_commute_at m _ _ _ _ _ _)
    (series_commute_at m _ _ _ _ _ _)).1
  have := operators_commute_at q m
  dsimp only
  rw [← model_action m M Y,virtual_act_at,← sh]
  unfold baseAt tangentAlong
  refine ⟨fun n hn => ?_,?_,?_⟩
  · rw [prod]
    exact A7.relative_shift _ _ _ (seg_zero_at m A) z n hn
  · rw [seg_relative_at,seg_relative_at,prod,mul]
    abel
  rw [prod]
  exact relative_pair_in (operatorsAt q m) (segAt m A) (seriesAt m R H r) (segAt m T)
    (seg_zero_at m A) z (seg_zero_at m T)
    (series_mem_at q m _ _ _) (series_mem_at q m _ _ _) (series_mem_at q m _ _ _)

#check total_terms
#print axioms total_terms

end H4.Stacks433.EulerGeometry
end
