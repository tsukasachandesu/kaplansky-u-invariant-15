import H4SeedGrHyperplane
import H4Work05Sixth
import H4SurfaceRestriction

/-! # 無限遠の旗の各切断を一般ファイバー上で計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.Work.T05.Infinity
open Compactification (closure projective affine whole O1 hyperplane)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)
  {D : Scheme.{0}} [IsIntegral D] (r : D ⟶ z.Y) [IsClosedImmersion r]

abbrev toClosure := jD z r ≫ edge z

instance noeth_infinity_fiber : AlgebraicGeometry.IsNoetherian (H4.Generic.Cycles.fiber r (p z)) :=
  Diagonal.noeth (pullback.fst (H4.Generic.eta D ≫ r) (p z))

instance noeth_infinity_total : AlgebraicGeometry.IsNoetherian (total r (p z)) :=
  Hironaka.isNoetherian_of_locallyOfFiniteType (toClosure z r)

abbrev fiberLine := ((O1 z).pull (toClosure z r)).pull (incl r (p z))

variable (qp : H4.LM.QuasiProjective (Compactification.baseMapToField z))

omit [IsIntegral D] in
include qp in
theorem qp_over :
    H4.LM.QuasiProjective (toClosure z r ≫ Compactification.baseMapToField z) := by
  obtain ⟨n,u,hu,e⟩ := qp
  exact ⟨n,toClosure z r ≫ u,inferInstance,by rw [Category.assoc,e]⟩

def cutOver (h : H4.LM.QuasiProjective (Compactification.baseMapToField z)) :
    AddMonoid.End (CH (total r (p z)) 0) :=
  H4.Work.T04.first ((O1 z).pull (toClosure z r)) 0 (qp_over z r h)

omit [IsIntegral D] in
theorem cutOver_closed (v : CH (total r (p z)) 0) :
    intoClosure (edge z) (p z) r (cutOver z r qp v) =
      hyperplane z qp (intoClosure (edge z) (p z) r v) := by
  simp only [intoClosure,AddMonoidHom.comp_apply,← closedPush_comp]
  exact H4.Work.T04.first_closedPush qp (O1 z) 0 (toClosure z r) (qp_over z r qp) v

theorem cutOver_generic (v : CH (total r (p z)) 0) (y : H4.Generic.Cycles.fiber r (p z))
    (e : resCH r (p z) 0 v = prime 0 y) :
    resCH r (p z) 0 (cutOver z r qp v) = (fiberLine z r).firstPrime 0 y :=
  H4.Work.T04.first_generic_prime r (p z) (qp_over z r qp) ((O1 z).pull (toClosure z r)) 0 e

#print axioms cutOver_closed
#print axioms cutOver_generic
end H4.Work.T05.OnFiber.Projective
end
