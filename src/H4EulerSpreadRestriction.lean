import H4EulerSpreadOpen
import H4EulerGraph

/-! # 射影束のモーメントと制限の可換性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.Work.T06 H4.Generic.Cycles.Low
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}
variable [Infinite k] [Infinite K]
    {j : V ⟶ P} [IsPreimmersion j] [Flat j]
    [AlgebraicGeometry.IsNoetherian P] [AlgebraicGeometry.IsNoetherian V]
    {s : P ⟶ Spec (.of k)} [LocallyOfFiniteType s] {t : V ⟶ Spec (.of K)}
    [LocallyOfFiniteType t]

theorem moment_open (A : Source s) [Smooth A.f] [GeometricallyIntegral A.f]
    (D : Source t) [Smooth D.f] [GeometricallyIntegral D.f]
    {a : D.Y ⟶ A.Y} (pb : IsPullback a D.f A.f j) (L : Line A.Y)
    (m : ℤ) (n : ℕ) (z : CH P m) :
    openChow j m (momAt m A L n z) = momAt m D (L.pull a) n (openChow j m z) := by
  have := source_noetherian s A
  have := source_noetherian t D
  have : IsPreimmersion a := by rw [← pb.isoPullback_hom_fst]; infer_instance
  have : Flat a := by rw [← pb.isoPullback_hom_fst]; infer_instance
  change openChow j m (properPush A.f (Work.T03.descend s A) m
    ((first L A.qp m ^ n) (flatPull A.f m z))) =
    properPush D.f (Work.T03.descend t D) m
    ((first (L.pull a) D.qp m ^ n) (flatPull D.f m (openChow j m z)))
  rw [Change.proper_open pb _ (Work.T03.descend t D),power_open a A.qp D.qp,flat_open pb.w]

#print axioms moment_open

end H4.Stacks433.EulerGeometry.Spread
end
