import H4A7Target
import H4A7Series

/-! # A7　ファイバー積の Whitney 公式を素サイクル上の二重の順像で判定する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A7
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

theorem target_zero (Y : Source p) : targetMoment M Y 0 = 1 := by
  have := source_noetherian p Y
  let A := (M Y).2
  have := source_noetherian _ A.space
  have c := (covered p).charts A
  apply AddMonoidHom.ext
  intro z
  exact (c.projection A.space.qp 8 _ le_rfl z).trans (if_pos rfl)

section
variable {W Y : Source p} (g : Y.Y ⟶ W.Y) [IsProper g] (e : g ≫ₘ W.f = Y.f)

theorem moved_zero : movedSource M g e 0 = 1 := by
  have := source_noetherian p Y
  let A := (M W).1
  let D := changed g e A.space
  have := source_noetherian _ D
  have : AlgebraicGeometry.IsNoetherian (pullback g A.space.f) := source_noetherian _ D
  have c := (covered (W.f ≫ₘ p)).charts A
  have f := c.base_change_line (Y.f ≫ₘ p) (IsPullback.of_hasPullback g A.space.f).flip
  apply AddMonoidHom.ext
  intro z
  exact (Fiber.projection D.qp f 8 _ le_rfl z).trans (if_pos rfl)

theorem pulled_relative : pulledCap g e projections M =
    relativeSeries (movedSource M g e) (targetMoment M Y) := by
  rw [pulledCap,target_chern]
  rfl

end

variable (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f]

def fromB (W : Source p) :=
  movedSource M (W:=B) (Y:=totalSpace B W) (square B W).f rfl

def fromW (W : Source p) :=
  movedSource M (W:=W) (Y:=totalSpace B W) (pullback.fst W.f B.f) pullback.condition

/-- 作用の積は写像の合成。使う交点数は各超平面の相対次元より 0–6 高い冪だけ。 -/
def MomentSquare : Prop :=
  ∀ W : Source p, ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∀ x : (totalSpace B W).Y,
    whitneySum (A5.sourceMoment M (totalSpace B W)) (targetMoment M (totalSpace B W)) n
      (prime 8 x) =
    whitneySum (fromW M B W) (fromB M B W) n (prime 8 x)

theorem bundle_iff : BundleWhitney B M projections ↔ MomentSquare M B := by
  have pointwise (W : Source p) :
      (∀ n, 1 ≤ n → n ≤ 6 →
        cap M projections (totalSpace B W) n =
          whitneySum
            (pulledCap (W:=B) (Y:=totalSpace B W) (square B W).f rfl projections M)
            (pulledCap (W:=W) (Y:=totalSpace B W) (pullback.fst W.f B.f)
              pullback.condition projections M) n) ↔
      (∀ n, 1 ≤ n → n ≤ 6 →
        whitneySum (A5.sourceMoment M (totalSpace B W)) (targetMoment M (totalSpace B W)) n =
          whitneySum (fromW M B W) (fromB M B W) n) := by
    rw [pulled_relative,pulled_relative]
    exact relative_iff _ _ _ _ (A5.source_zero M _) (target_zero M _)
      (moved_zero M (W:=B) (Y:=totalSpace B W) (square B W).f rfl)
      (moved_zero M (W:=W) (Y:=totalSpace B W) (pullback.fst W.f B.f) pullback.condition)
      (moved_commute M (W:=B) (Y:=totalSpace B W) (square B W).f rfl)
  constructor
  · intro h W n hn ht x
    exact DFunLike.congr_fun ((pointwise W).mp (h W) n hn ht) _
  · intro h W
    apply (pointwise W).mpr
    intro n hn ht
    apply ext_prime
    exact h W n hn ht

#print axioms bundle_iff
end H4.Stacks433.A7
end
