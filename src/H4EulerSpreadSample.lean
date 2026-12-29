import H4EulerSpreadFundamental
import H4EulerSections
import H4EulerGraph

/-! # 底を替えた後の二つの射影束のモーメントを滑らかな試験スキーム上で比較する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
open H4.Work.T06 Hironaka H4.Stacks433.Cotangent H4.Stacks433.Cotangent.ClosedLift
variable {ι : Type} {φ : k →+* K} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)}
    {d : Y ⟶ X} [IsPreimmersion d] [Flat d]
    {s : P ⟶ Spec (.of k)} {t : V ⟶ Spec (.of K)} {i : P ⟶ X} {e : V ⟶ Y} {j : V ⟶ P}
open scoped Classical
variable {A : Projectivization p s i} {B : Projectivization q t e} (C : Image A B d j)
variable (base : d ≫ₘ p = q ≫ₘ Spec.map (CommRingCat.ofHom φ))
    (b : Parameters k φ ι)
variable {W Z : Scheme.{0}} {F : W ⟶ V}
    {r : T ⟶ A.space.Y} {π : T ⟶ W} {l : Z ⟶ B.space.Y} {ρ : Z ⟶ W}
    (α : IsPullback r π A.space.f (F ≫ₘ j)) (β : IsPullback l ρ B.space.f F)

omit [IsPreimmersion d] [Flat d] in
theorem Image.frames_over (g : Z ⟶ T) (h : g ≫ₘ r = l ≫ₘ C.r) :
    Nonempty (Cycles.Frames.FrameChange (frames (B.hyperplane.pull l))
      (frames ((A.hyperplane.pull r).pull g))) := by
  rw [← Line.pull_comp,h,Line.pull_comp]
  obtain ⟨c⟩ := Work.T09.Direct.pull_change l C.line.some
  refine ⟨⟨c.scale,fun {_ _} e => ?_⟩⟩
  rw [pulled_ratio,pulled_ratio]
  exact c.law e

variable [Fintype ι] (dim : (ResidueHeight.tr (Spec.map (CommRingCat.ofHom φ))).toNat =
    Fintype.card ι)
    [IsIntegral X] [Smooth p] [IsIntegral Y] [Smooth q]
    [Infinite K] [IsIntegral W] [IsIntegral T] [IsIntegral Z]
    [AlgebraicGeometry.IsNoetherian T] [AlgebraicGeometry.IsNoetherian Z]
    [IsProper π] [IsProper ρ]
    {w : W ⟶ Spec (.of K)} [Smooth w] [Smooth (π ≫ₘ w)] [Smooth (ρ ≫ₘ w)]

include C α β base b dim in
theorem Image.sample (u : QuasiProjective (π ≫ₘ w)) (v : QuasiProjective (ρ ≫ₘ w))
    (dπ : DivisorCriterion π) (dρ : DivisorCriterion ρ) (m : ℤ) (n : ℕ) :
    properPush π dπ m ((first (A.hyperplane.pull r) u m ^ (n + Fintype.card ι))
      (prime m (genericPoint T))) =
    properPush ρ dρ m ((first (B.hyperplane.pull l) v m ^ n) (prime m (genericPoint Z))) := by
  obtain ⟨g,hg,gπ,gr,h⟩ := C.fundamental base b α β dim u
  obtain ⟨eq⟩ := C.frames_over g gr
  have vu : QuasiProjective (g ≫ₘ π ≫ₘ w) := by rw [← Category.assoc,gπ]; exact v
  have line : first (B.hyperplane.pull l) v m =
      first ((A.hyperplane.pull r).pull g) vu m := by
    apply ext_prime
    intro x
    unfold first
    rw [Work.T04.first_prime,Work.T04.first_prime]
    exact (Cycles.Frames.firstPrime_invariant _ eq m x).symm
  have pow (j : ℕ) (z : CH Z m) :
      (first (A.hyperplane.pull r) u m ^ j) (closedPush g m z) =
        closedPush g m ((first (B.hyperplane.pull l) v m ^ j) z) := by
    rw [line]
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ']
      exact (congrArg (first (A.hyperplane.pull r) u m) ih).trans
        (first_closed _ u m g vu _).symm
  have cmp : properPush ρ dρ m = (properPush π dπ m).comp (closedPush g m) := by
    rw [← properPush_eq_closedPush,← properPush_comp]
    simp only [gπ]
  rw [pow_add]
  change properPush π dπ m ((first (A.hyperplane.pull r) u m ^ n)
    ((first (A.hyperplane.pull r) u m ^ Fintype.card ι) (prime m (genericPoint T)))) = _
  rw [h (divisorCriterion_closed g),
    properPush_eq_closedPush g,pow,cmp,AddMonoidHom.comp_apply]

#print axioms Image.sample

end H4.Stacks433.EulerGeometry.Spread
end
