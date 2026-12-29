import H4A5Target
import H4A5Virtual
import H4A4Models

/-! # A5　閉埋め込みで底の接束に由来する項を消去する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

/-- 源の通常の接束と法直線だけを比較すればよい。素サイクルでの 1–6 次に限定する。 -/
def SourceWhitney : Prop :=
  ∀ {W : Source p} {l : Line W.Y} (c : Component p W), Normal l c →
    letI := c.closed
    let a := (tangentData M projections).domain
    ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ∀ y : c.D.Y,
      closedPush c.i 8 (addLine (a c.D) (c₁ c.D 8 (l.pull c.i)) n (prime 8 y)) =
        a W n (closedPush c.i 8 (prime 8 y))

theorem normal_of_source (h : SourceWhitney M) : NormalWhitney M projections := by
  intro W l c hc n hn ht z
  have := c.closed
  let a := (tangentData M projections).domain
  let b := (tangentData M projections).target
  let t := c₁ c.D 8 (l.pull c.i)
  let r := closedPush c.i 8
  have hz : a c.D 0 = 1 := Todd.virtual_zero _ _
  have ha (j : ℕ) (x : CH c.D.Y 8) :
      r (cutSix (addLine (a c.D) t) j x) = cutSix (a W) j (r x) := by
    by_cases hj : 1 ≤ j ∧ j ≤ 6
    · rw [cutSix,cutSix,if_pos hj,if_pos hj]
      have e : r.comp (addLine (R:=AddMonoid.End (CH c.D.Y 8)) (a c.D) t j) = (a W j).comp r := by
        apply ext_prime
        exact h c hc j hj.1 hj.2
      exact DFunLike.congr_fun e x
    · rw [cutSix,cutSix,if_neg hj,if_neg hj]
      exact map_zero _
  have hb (j : ℕ) (x : CH c.D.Y 8) : r (b c.D j x) = b W j (r x) :=
    target_push M (Y:=c.D) (W:=W) c.i c.overBase j x
  have e := Todd.virtual_natural r _ _ _ _ ha hb n z
  rw [cut_virtual,cut_virtual,virtual_line _ _ _ hz n ht] at e
  exact e

theorem whitney_of_source [QuasiCompact p] [CompactSpace P] (h : SourceWhitney M) :
    Whitney (chernData M) :=
  Work.T06.whitney M projections _ _ (normal_of_source M h)

theorem closed_of_source [QuasiCompact p] [CompactSpace P]
    (h : SourceWhitney (models p)) (W : Source p) (ls : List (Line W.Y)) :
    let D := chernData (models p)
    send D W (Work.T06.act W ls (fundamental D W)) ∈ (corrected D.terms).M
      (Corrected.codim W + ls.length) :=
  Work.T06.closed _ (whitney_of_source _ h) W ls

#print axioms normal_of_source
#print axioms closed_of_source
end H4.Stacks433.A5
end
