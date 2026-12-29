import H4TowerEightSupport

/-! # 円柱への移行は既存のアフィン束の生成を用いる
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

open MvPolynomial

theorem poly_rank (A : Type) [CommRing A] :
    Frame.Rank (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 1) A)))) 1 := by
  intro K _ a
  let := (Spec.preimage a).hom.toAlgebra
  have he : a = Spec.map (CommRingCat.ofHom (algebraMap A K)) := (Spec.map_preimage a).symm
  rw [he]
  let e := algebraTensorAlgEquiv A (σ:=Fin 1) K
  exact ⟨pullbackSpecIso A K (MvPolynomial (Fin 1) A) ≪≫
    (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).symm⟩

variable {P : Witness F} {b : F →+* A}

private theorem pulled {X Y : Scheme.{0}} (p : Y ⟶ X)
    [∀ x, IrreducibleSpace (p.fiber x)] [Flat p] [AlgebraicGeometry.IsNoetherian Y]
    (a : FiberConditions p) (x : X) :
    pullCH p a 0 (prime 0 x) = prime 0 (liftPoint p x) := by
  change cl 0 (H4.LM.BaseChange.pullCycle p (Finsupp.single x 1)) = _
  rw [pull_eq]
  change cl 0 (Finsupp.mapDomain _ _) = _
  rw [Finsupp.mapDomain_single]; rfl

theorem Generates.poly [IsNoetherianRing A] [IsDomain A] (h : Generates P b) :
    Generates P ((algebraMap A (MvPolynomial (Fin 1) A)).comp b) := by
  let B := MvPolynomial (Fin 1) A
  let p := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hr : Frame.Rank p 1 := poly_rank A
  have : GeometricallyIntegral p := hr.integral
  have : Flat p := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : LocallyOfFinitePresentation p := by
    unfold p
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  intro N gen good t
  apply Frame.of_fiber_primes p hr.affine N _ t
  intro x
  let a := conditions_of_geometricallyReduced p
  rw [← pulled p a]
  refine h (N.comap (H4.Generic.Cycles.Flag.pullCH p a 0)) ?_ ?_ x
  · intro z hz
    rw [AddSubgroup.mem_comap,pulled]
    have e : z = genericPoint (Spec (.of A)) := by
      rw [genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext hz
    have eq : liftPoint p (genericPoint (Spec (.of A))) = genericPoint (Spec (.of B)) :=
      (Specializes.antisymm ((le_lift p (genericPoint _) _).mpr
        (genericPoint_specializes _)) (genericPoint_specializes _)).eq
    rw [e,eq]
    exact gen _ (by rw [genericPoint_eq_bot_of_affine]; rfl)
  · intro z hz
    rw [AddSubgroup.mem_comap,pulled]
    apply good
    refine Good.over (P:=P) (b:=b) (algebraMap A B) rfl (liftPoint p z) ?_
    change Good P b (p (liftPoint p z))
    rwa [projection]

theorem Generates.cylinder [IsNoetherianRing A] [IsDomain A] (h : Generates P b) :
    Generates P ((Polynomial.C (R:=A)).comp b) := by
  apply h.poly.iso (uniqueAlgEquiv A (Fin 1)).symm.toRingEquiv
  exact RingHom.ext fun x => (uniqueAlgEquiv A (Fin 1)).symm.commutes (b x)

#print axioms poly_rank
#print axioms Generates.cylinder
end H4.Tower.Eight
end
