import H4LinesFromGr
import H4EulerGroundFiber

/-! # 六平面の無限遠の超平面作用を各射影因子の作用に直す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.Stacks433.Two H4.Stacks433.Homogeneous H4.Work.T04.Hyperplane
open H4.Work.T05.OnFiber

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    {p : X ⟶ pt} {q : Y ⟶ pt} [LocallyOfFiniteType p] [LocallyOfFiniteType q]

abbrev coordOp (a : QuasiProjective p) (f : X ⟶ P) (m : ℤ) :=
  Work.T04.first (bundle f) m a

theorem coord_flat (a : QuasiProjective p) (b : QuasiProjective q) (g : Y ⟶ X)
    [Smooth g] [GeometricallyIntegral g] (f : X ⟶ P) (m : ℤ) (k : ℕ) (z : CH X m) :
    flatPull g m ((coordOp a f m ^ k) z) =
    (coordOp b (g ≫ₘ f) m ^ k) (flatPull g m z) := by
  have e := Work.T04.flat_power g (bundle f) m a b k z
  rw [Compactification.bundle_pull] at e
  exact e

theorem coord_open (a : QuasiProjective p) (b : QuasiProjective q) (g : Y ⟶ X)
    [IsOpenImmersion g] (f : X ⟶ P) (m : ℤ) (k : ℕ) (z : CH X m) :
    openChow g m ((coordOp a f m ^ k) z) =
    (coordOp b (g ≫ₘ f) m ^ k) (openChow g m z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have t (x : CH X m) : openChow g m (coordOp a f m x) =
        coordOp b (g ≫ₘ f) m (openChow g m x) := by
      have e := Work.T04.cap_restrict g (bundle f) m (Work.T04.kills a _ _) x
      unfold coordOp
      rw [← Compactification.bundle_pull]
      exact e
    rw [pow_succ',pow_succ']
    exact (t _).trans (congrArg (coordOp b (g ≫ₘ f) m) ih)

namespace Rays
open Two.Six.Local
attribute [local instance] MvPolynomial.gradedAlgebra
local instance : AlgebraicGeometry.IsNoetherian B.Y := source_noetherian _ B

theorem line_eq (m : ℤ) : c₁ B m line = coordOp B.qp dir m := by
  have e : Nonempty (Frames.FrameChange (Universal.plane.O1.pull Universal.plane.edge) (bundle dir)) := by
    rw [Two.Six.Local.Plane.O1,Compactification.bundle_pull]
    have a : Universal.plane.edge ≫ₘ Universal.plane.homogeneous = dir ≫ₘ Head.embed ℚ 14 := pullback.condition
    rw [a]
    have t := Head.rest_same (Head.prepend_std ℚ 14 dir).symm
    rw [Head.rest_prepend] at t
    exact change_of_sections (fun i : Fin 15 => sectionAt (dir ≫ₘ Head.embed ℚ 14) i.succ)
      (sectionAt dir) (std_spans dir) t
  obtain ⟨h⟩ := e
  have : AlgebraicGeometry.IsNoetherian Universal.plane.atInfinity := source_noetherian _ B
  unfold coordOp c₁ Work.T06.first
  apply ext_prime
  intro x
  rw [Work.T04.first_prime,Work.T04.first_prime]
  refine (Frames.firstPrime_invariant _ ⟨h.scale,?_⟩ m x).symm
  intro y z t
  change (frames ((Work.T04.asLine Universal.plane.O1).pull Universal.plane.edge)).ratioGerm t * _ = _
  rw [Ground.ratio_pull]
  exact h.law t

#print axioms line_eq
#print axioms coord_open
end Rays
end H4.Stacks433.EulerGeometry.Lines
end
