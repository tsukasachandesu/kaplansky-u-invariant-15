import H4TowerEightSeven

/-! # 前埋め込みでは台の点の剰余体が変わらない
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

def Holds (P : Witness F) (s : X ⟶ Spec (.of F)) (x : X) : Prop :=
  ∀ (K : Type) [Field K] (g : X.residueField x →+* K), P K (g.comp (atPoint s x))

theorem Holds.get {s : X ⟶ Spec (.of F)} {x : X} (h : Holds P s x) :
    P (X.residueField x) (atPoint s x) := h _ (RingHom.id _)

theorem at_comp (j : X ⟶ Y) (s : Y ⟶ Spec (.of F)) (x : X) :
    atPoint (j ≫ s) x = (j.residueFieldMap x).hom.comp (atPoint s (j x)) := by
  unfold atPoint
  rw [← Category.assoc,← j.SpecMap_residueFieldMap_fromSpecResidueField,
    Category.assoc,Spec.preimage_comp,Spec.preimage_map]
  rfl

theorem holds_over (j : X ⟶ Y) [IsPreimmersion j] (s : Y ⟶ Spec (.of F)) (x : X) :
    Holds P (j ≫ s) x ↔ Holds P s (j x) := by
  let e := RingEquiv.ofBijective (j.residueFieldMap x).hom
    (H4.LM.residueBijectiveOfStalkSurjective j x (j.stalkMap_surjective x))
  constructor
  · intro h K _ g
    have a := h K (g.comp e.symm.toRingHom)
    rw [at_comp] at a
    have eq : (g.comp e.symm.toRingHom).comp
        ((j.residueFieldMap x).hom.comp (atPoint s (j x))) = g.comp (atPoint s (j x)) := by
      exact RingHom.ext fun t => congrArg g (e.symm_apply_apply _)
    rwa [eq] at a
  · intro h K _ g
    rw [at_comp]
    exact h K (g.comp (j.residueFieldMap x).hom)

theorem point_le (x : Spec (.of A)) :
    x.asIdeal ≤ RingHom.ker (Spec.preimage ((Spec (.of A)).fromSpecResidueField x)).hom := by
  let i := (Spec (.of A)).fromSpecResidueField x
  have e : PrimeSpectrum.comap (Spec.preimage i).hom ⊥ = x := by
    change Spec.map (Spec.preimage i) (⊥ : PrimeSpectrum ((Spec (.of A)).residueField x)) = x
    rw [Spec.map_preimage]
    exact Scheme.fromSpecResidueField_apply _ _
  have t := congrArg PrimeSpectrum.asIdeal e
  rw [PrimeSpectrum.comap_asIdeal] at t
  exact le_of_eq t.symm

theorem Good.holds {b : F →+* A} {x : Spec (.of A)} (h : Good P b x) :
    Holds P (Spec.map (CommRingCat.ofHom b)) x := by
  intro K _ g
  unfold atPoint
  rw [Spec.preimage_comp,Spec.preimage_map]
  exact h K (g.comp (Spec.preimage ((Spec (.of A)).fromSpecResidueField x)).hom)
    (fun a ha => (map_eq_zero_iff g g.injective).mpr (point_le x ha))

#print axioms holds_over
#print axioms Good.holds
end H4.Tower.Eight
end
