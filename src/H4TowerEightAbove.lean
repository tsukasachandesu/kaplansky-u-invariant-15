import H4TowerEightFiber

/-! # 像の閉包の一般ファイバーと平坦引き戻しの点を一致させる
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.Generic.Cycles.Flag
open Kap15.H4Coordinates.Cuts
namespace H4.Tower.Eight
set_option maxHeartbeats 740000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F E : Type} [Field F] [Field E] {A B : Type} [CommRing A] [CommRing B]

open Kap15 H4.Work.T09.IndexDegree
variable {X Y Z : Scheme.{0}} {P : Witness F}
open Topology TopologicalSpace
open Kap15.H4Coordinates Kap15.QuadricCycle.Chart
open H4.Generic
variable {S V D : Scheme.{0}} (v : V ⟶ S) (s : Y ⟶ S)
    [IsIntegral D] (i : D ⟶ V) [IsClosedImmersion i]

abbrev above : fiber (i ≫ v) s ⟶ total v s :=
  incl (i ≫ v) s ≫ overDivisor v s i

omit [IsClosedImmersion i] in
theorem above_fst (z : fiber (i ≫ v) s) :
    pullback.fst v s (above v s i z) = i (genericPoint D) := by
  rw [above, Scheme.Hom.comp_apply,over_fst,(mem_range_iff _ _ _).mp (Set.mem_range_self z)]

omit [IsClosedImmersion i] in
theorem above_snd :
    (above v s i ≫ pullback.snd v s) = pullback.snd (eta D ≫ i ≫ v) s := by
  simp only [above,overDivisor,Category.assoc,pullbackRightPullbackFstIso_inv_snd_snd]
  simp only [incl,H4.Generic.slice,pullback.map,pullback.lift_snd,Category.comp_id]

omit [IsClosedImmersion i] in
theorem above_base :
    (above v s i ≫ pullback.fst v s ≫ v) = pullback.fst (eta D ≫ i ≫ v) s ≫ eta D ≫ i ≫ v := by
  rw [pullback.condition,← Category.assoc,above_snd,pullback.condition]

theorem above_range (z : total v s) :
    z ∈ Set.range (above v s i) ↔ pullback.fst v s z = i (genericPoint D) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact above_fst v s i u
  · intro h
    obtain ⟨w,rfl⟩ := (over_range v s i z).mpr ⟨_,h.symm⟩
    rw [over_fst] at h
    obtain ⟨u,rfl⟩ := (mem_range_iff _ _ w).mpr (i.isEmbedding.injective h)
    exact ⟨u,rfl⟩

theorem above_generic [IsIntegral (fiber (i ≫ v) s)]
    [∀ x, IrreducibleSpace ((pullback.fst v s).fiber x)] [Flat (pullback.fst v s)] :
    above v s i (genericPoint (fiber (i ≫ v) s)) =
      liftPoint (pullback.fst v s) (i (genericPoint D)) := by
  let j := above v s i
  let z := genericPoint (fiber (i ≫ v) s)
  obtain ⟨w,hw⟩ := (above_range v s i _).mpr (projection (pullback.fst v s) (i (genericPoint D)))
  have hl : j w ≤ j z := (genericPoint_specializes w).map j.continuous
  change above v s i w ≤ _ at hl
  rw [hw] at hl
  exact (Specializes.antisymm hl ((le_lift (pullback.fst v s) _ _).mpr
    (above_fst v s i z).le)).eq

#print axioms above_range
#print axioms above_generic
end H4.Tower.Eight
end
