import H4EulerBase
import H4Work05SpanFlat

/-! # フレームの変更を許す射影モーメントの滑らかな引き戻し -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.IncidenceChart
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Diagonal
open H4.LM H4.Work.T04.Hyperplane H4.Work.T05 H4.Work.T05.Infinity
open H4.Work.T05.OnFiber H4.Work.T06

namespace H4.Stacks433.EulerGeometry.Grass
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {K L : Type} [Field K] [Field L] [Infinite K] [Infinite L]
    {X Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    {p : X ⟶ Spec (.of K)} {s : Y ⟶ Spec (.of L)}
    [LocallyOfFiniteType p] [LocallyOfFiniteType s]

theorem frame_first (q : QuasiProjective p) (m : ℤ)
    {F G : Cycles.Frames X} (c : Cycles.Frames.FrameChange F G) :
    Work.T04.first F m q = Work.T04.first G m q := by
  apply ext_prime
  intro x
  rw [Work.T04.first_prime,Work.T04.first_prime]
  exact (Cycles.Frames.firstPrime_invariant _ c m x).symm

theorem pull_moment (D : Source p) (A : Source s)
    [Smooth D.f] [Smooth A.f] [GeometricallyIntegral D.f] [GeometricallyIntegral A.f]
    {g : Y ⟶ X} [Smooth g] [GeometricallyIntegral g] {f : A.Y ⟶ D.Y}
    (sq : IsPullback f A.f D.f g) {F : Cycles.Frames D.Y} {G : Cycles.Frames A.Y}
    (c : Cycles.Frames.FrameChange (F.pull f) G) (m : ℤ) (n : ℕ) (x : CH X m) :
    flatPull g m (momAt m D (Work.T04.asLine F) n x) =
      momAt m A (Work.T04.asLine G) n (flatPull g m x) := by
  have := source_noetherian _ D
  have := source_noetherian _ A
  have : Smooth f := MorphismProperty.of_isPullback sq.flip inferInstance
  have : GeometricallyIntegral f := MorphismProperty.of_isPullback sq.flip inferInstance
  have t : (flatPull A.f m).comp (flatPull g m) = (flatPull f m).comp (flatPull D.f m) := by
    apply ext_prime
    intro y
    simp only [AddMonoidHom.comp_apply,flatPull_prime]
    apply congrArg (prime m)
    have h (z : A.Y) : z ≤ Flag.liftPoint A.f (Flag.liftPoint g y) ↔
        z ≤ Flag.liftPoint f (Flag.liftPoint D.f y) := by
      rw [Flag.le_lift,Flag.le_lift,Flag.le_lift,Flag.le_lift,
        ← Scheme.Hom.comp_apply,← sq.w,Scheme.Hom.comp_apply]
    exact (Specializes.antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)).eq
  have u : flatPull A.f m (flatPull g m x) = flatPull f m (flatPull D.f m x) :=
    DFunLike.congr_fun t x
  change flatPull g m (properPush D.f (Work.T03.descend _ D) m
    ((Work.T06.first (Work.T04.asLine F) D.qp m ^ n) (flatPull D.f m x))) =
      properPush A.f (Work.T03.descend _ A) m
        ((Work.T06.first (Work.T04.asLine G) A.qp m ^ n) (flatPull A.f m (flatPull g m x)))
  rw [base_change sq _ (Work.T03.descend _ A),u,Work.T04.first_asLine,
    Work.T04.first_asLine,← frame_first A.qp m c]
  have v := Work.T04.flat_power f F m D.qp A.qp n (flatPull D.f m x)
  exact congrArg (properPush A.f (Work.T03.descend _ A) m) v

#print axioms pull_moment

end H4.Stacks433.EulerGeometry.Grass
end
