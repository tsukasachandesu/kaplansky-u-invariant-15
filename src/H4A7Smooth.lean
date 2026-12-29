import H4A5Whitney
import H4A3SplitBundle

/-! # A7　滑らかな底での補正作用
A4 と A5 を使い、接束の射影化と切断の Whitney 公式を入力から除く。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel H4.LM.Truncated
open H4.Stacks433.A3 H4.Stacks433.Cotangent H4.Stacks433.Homogeneous H4.Work.T06
namespace H4.Stacks433.A7
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [AlgebraicGeometry.IsNoetherian X]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (h : Line B.Y)
    (bundle : BundleWhitney B (models p) projections)

include bundle in
/-- 指定された整数作用には第 1–8 項の法 8 での比較だけを使う。 -/
def smooth_of_head (hd : A4.RelativeDim B 5) (Q : ℕ → AddMonoid.End (CH X 0))
    (head : ∀ i : ℕ, 0 < i → i ≤ 8 → ∀ x : X, reduce 8
      (properPush B.f (Work.T03.descend p B) 0 ((c₁ B 0 h ^ (5+i)) (pullB B 0 (prime 0 x)))) =
        reduce 8 (Q i (prime 0 x))) :
    Operators (chernData (models p)).terms Q :=
  of_head_mod8 B _ h (total_dim_of_height B 5 (A4.lift_height B hd)) Q head
    A5.smooth_whitney
    (relative B _ projections (fun W => Work.T03.norm_formula p W.f)
      (Work.T03.curve_degree p) bundle)

include bundle in
/-- 順像で正規化した整数作用。 -/
def smooth_moments (hd : A4.RelativeDim B 5) :
    Operators (chernData (models p)).terms (A3.act p 0 (A4.segreSeries B h 5)) := by
  refine smooth_of_head B h bundle hd _ ?_
  intro i _ _ x
  rw [A4.segre_act B h hd,A4.moments,hyper_eq]
  rfl

include bundle in
def smooth_charts (c : Fiber.Charts p B.f (frames h) 5) (a : Series p)
    (e : EulerSix B h (A3.act p 0 a)) :
    Operators (chernData (models p)).terms (A3.act p 0 (gradedRightInv (six p a))) := by
  have := source_noetherian p B
  refine smooth_of_head B h bundle (Fiber.relative_dim B h c) _ ?_
  intro i _ _ x
  rw [A3.quotient]
  exact congrArg (reduce 8) (Work.T06.segre _ _ _ _ (Fiber.relation B h c a e) i (prime 0 x))

include bundle in
def smooth_split (q : H4.LM.QuasiProjective p) (N : Fin 6 → Line X)
    (rep : SplitBundle (n:=5) N B.f h) :
    Operators (chernData (models p)).terms
      (A3.act p 0 (gradedRightInv (six p (splitSeries q (sixLines N))))) :=
  smooth_charts B h bundle (rep.charts p) _ (SplitBundle.euler q B h N rep)

#print axioms smooth_moments
#print axioms smooth_split
end H4.Stacks433.A7
end
