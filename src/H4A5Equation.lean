import H4A5Order

/-! # A5　法直線の切断を茎のイデアルで判定する -/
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

open H4.Generic Topology IsLocalRing

section
variable {T : Scheme.{0}} (L : H4.Generic.Cycles.Frames T) (x z : T)

/-- 閉包上で局所方程式を与える。有理切断との一致は剰余体でだけ必要。 -/
def LocalEquation : Prop :=
  ∃ u : (LocalRing x)ˣ, ∀ y : T, ∀ h : y ⋖ x, ∃ a : LocalRing y,
    germ h.1.le a - L.ratioGerm h.1.le * u.val ∈ maximalIdeal (LocalRing x) ∧
    (y = z → vanishing h.1.le ⊔ Ideal.span {a} = maximalIdeal (LocalRing y)) ∧
    (y ≠ z → IsUnit a)

theorem simple_of_equation [AlgebraicGeometry.IsNoetherian T]
    (e : LocalEquation L x z) : SimpleZero L x z := by
  obtain ⟨u,hu⟩ := e
  refine ⟨u,fun y h => ?_⟩
  obtain ⟨a,ha,atZ,away⟩ := hu y h
  have hv := (L.ratioUnit h.1.le).mul u.isUnit
  have gen : IsUnit (germ h.1.le a) := by
    by_contra bad
    have m := (maximalIdeal (LocalRing x)).sub_mem ((mem_maximalIdeal _).mpr bad) ha
    rw [sub_sub_cancel] at m
    exact (mem_maximalIdeal _).mp m hv
  apply order_unique h.1.le (ordAt_spec h hv)
  by_cases hy : y = z
  · subst z
    rw [Finsupp.single_eq_same]
    refine ⟨a,1,1,0,gen,by simp,by simpa using ha,?_,by simp [colength],by simp⟩
    rw [colength,atZ rfl,Moving.maximal_colength]
    rfl
  · rw [Finsupp.single_eq_of_ne hy]
    refine ⟨a,1,0,0,gen,by simp,by simpa using ha,?_,by simp [colength],by simp⟩
    simp [colength,Ideal.span_singleton_eq_top.mpr (away hy)]
end

def NormalEquation : Prop :=
  ∀ {W : Source p} {l : Line W.Y} (c : Component p W), Normal l c →
    ∀ y : c.D.Y,
      LocalEquation (frames ((M W).1.hyperplane.tensor (l.pull (M W).1.space.f)))
        (Flag.liftPoint (M W).1.space.f (c.i y)) (cutMap M c (Flag.liftPoint (M c.D).1.space.f y))

omit [IsIntegral P] in
theorem order_of_equation (h : NormalEquation M) : NormalOrder M := by
  intro W l c hc y
  have := source_noetherian _ (M W).1.space
  exact simple_of_equation _ _ _ (h c hc y)

theorem whitney_of_equation [QuasiCompact p] [CompactSpace P] (h : NormalEquation (models p)) :
    Whitney (chernData (models p)) := whitney_of_order (order_of_equation _ h)

#print axioms whitney_of_equation
end H4.Stacks433.A5
end
