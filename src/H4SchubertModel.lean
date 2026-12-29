import H4SplitFamily
import H4IncidenceClass
import H4EtalePrincipal
import H4EtaleField

/-! Passing from a finite scalar extension and an ordinary split chart to
the terminal comparison. Flatness, finite fibres and surjectivity follow
from the base change square. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
open H4.Orthogonal.BigCell H4.Orthogonal.BigCell.Schubert
namespace Kap15.LowFlag.Reduction
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {Y W : Scheme.{0}} {q : Y ⟶ Spec (.of F)} {s : W ⟶ Y} {π : W ⟶ Spec (.of K)}
    (pb : IsPullback s π q (Spec.map (CommRingCat.ofHom (algebraMap F K))))

include pb in
theorem finite_cover [FiniteDimensional F K] : Flat s ∧ IsFinite s ∧ Function.Surjective s := by
  let i := CommRingCat.ofHom (algebraMap F K)
  have : IsFinite (Spec.map i) := (IsFinite.SpecMap_iff i).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat (Spec.map i) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Surjective s := MorphismProperty.of_isPullback pb.flip inferInstance
  exact ⟨MorphismProperty.of_isPullback pb.flip inferInstance,
    MorphismProperty.of_isPullback pb.flip inferInstance,s.surjective⟩

variable {a z : Fin 15 → F} (P : ∀ y : Y, QuotientAt q 5 15 y)
    (iso : ∀ y, inCoordinates (atResidue q y) a (P y))
    (e : Frame (Diag (algebraMap F K ∘ a)) 5)

structure ChartData where
  j : affine 5 K ⟶ W
  [opn : IsOpenImmersion j]
  baseChart : CategoryStruct.comp j π = chartBase K
  standard : (splitFamily pb.w P iso e).StandardChart j
  ci : IsClosed (splitFamily pb.w P iso e).incident
  ii : IsPreirreducible (splitFamily pb.w P iso e).incident
  cs : IsClosed (splitFamily pb.w P iso e).opposite
  io : IsPreirreducible (splitFamily pb.w P iso e).opposite

attribute [instance] ChartData.opn

namespace ChartData
variable {pb P iso e} (c : ChartData pb P iso e)

def realization : Realization c.j 15 :=
  (splitFamily pb.w P iso e).realization c.j c.standard c.ci c.ii c.cs c.io

variable [FiniteDimensional F K] (axis : direction e = algebraMap F K ∘ z)

def rational (axis : direction e = algebraMap F K ∘ z) : RationalChart c.realization s q z :=
  splitRational pb.w P iso e axis c.standard c.ci c.ii c.cs c.io

include axis in
/-- This calculation uses no Chow basis and no descent of rational equivalences. -/
theorem incidence_cycle [AlgebraicGeometry.IsNoetherian W] :
    Order.coheight (s (c.j (incidencePt 5 K))) = 8 ∧
    pullCycle s (Finsupp.single (s (c.j (incidencePt 5 K))) 1) =
      Finsupp.single (c.j (incidencePt 5 K)) 1 ∧
    testCycle c.j π (pullCycle s (Finsupp.single (s (c.j (incidencePt 5 K))) 1)) = 1 := by
  have flat := (finite_cover pb).1
  have fin := (finite_cover pb).2.1
  obtain ⟨hd,he⟩ := c.realization.split_point s (c.rational axis).flags
  refine ⟨hd,he,?_⟩
  rw [he]
  have h := c.realization.global_cycle 0
  rw [(intersection 5 K).2.2 0,one_smul] at h
  simp only [testCycle,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [h,pushCycle_single,origin_degree π c.baseChart,Finsupp.single_eq_same,
    Nat.cast_one,one_mul,Int.cast_one]

variable [GeometricallyIntegral q] [LocallyOfFiniteType q] [QuasiCompact q]

def geometry [CharZero F] (axis : direction e = algebraMap F K ∘ z)
    (B : SplitBasis c.realization) : SplitGeometry q z := by
  have flat := (finite_cover pb).1
  have fin := (finite_cover pb).2.1
  have : GeometricallyIntegral π := MorphismProperty.of_isPullback pb inferInstance
  have : LocallyOfFiniteType π := MorphismProperty.of_isPullback pb inferInstance
  have : QuasiCompact π := MorphismProperty.of_isPullback pb inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : AlgebraicGeometry.IsNoetherian W := ⟨⟩
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : GeometricallyReduced s := MorphismProperty.of_isPullback pb.flip (H4.Etale.reduced F K)
  exact {
    K := K
    W := W
    π := π
    j := c.j
    baseChart := c.baseChart
    geometry := c.realization
    s := s
    rational := c.rational axis
    schubert := B
    pull_principal := H4.Etale.pull_principal s π 8 }

end ChartData
#print axioms ChartData.incidence_cycle
#print axioms ChartData.geometry
end Kap15.LowFlag.Reduction
end
