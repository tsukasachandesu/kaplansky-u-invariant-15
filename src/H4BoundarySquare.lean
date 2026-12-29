import H4ConeCut
import H4DivisorGeneration

/-! Codimension two on the first hyperplane, with integral coefficients. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace Kap15.H4Coordinates.Cuts
open QuadricCycle.Chart H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Inside a proper irreducible divisor a codimension-two prime is a divisor. -/
theorem one_in_divisor {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Y) [IsClosedImmersion j]
    (hn : genericPoint Y ∉ Set.range j)
    {d : Y} (hd : d ∈ Set.range j) (hc : Order.coheight d = 1)
    (x : X) (hx : Order.coheight (j x) = 2) : Order.coheight x = 1 := by
  obtain ⟨u,rfl⟩ := hd
  have ht : j (genericPoint X) < genericPoint Y :=
    Low.strict_generic (fun e => hn ⟨_,e⟩)
  have ne : x ≠ genericPoint X := by
    rintro rfl
    have h := Order.coheight_anti (show j u ≤ j (genericPoint X) from
      (genericPoint_specializes u).map j.continuous)
    rw [hx,hc] at h
    norm_num at h
  have h : x ⋖ genericPoint X := by
    refine ⟨Low.strict_generic ne,fun t h k => ?_⟩
    exact Low.no_three hx ((closed_lt_iff j).mpr h) ((closed_lt_iff j).mpr k) ht
  simpa using Frames.codim_one_of_cover (X := X) h

variable {F E : Type} [Field F] [Field E] {m : ℕ}
  (a : Fin (m+6) → F) (g : Spec (.of E) ⟶ Spec (.of F))

private theorem second_mem (p : ↥(pullback g (projectBase (tail a)))) :
    pullback.snd g (projectBase a) (extendedCut a g p) ∈
      Proj.basicOpen (pieces a) (lin a (Pi.single (Fin.succ 0) 1)) ↔
    pullback.snd g (projectBase (tail a)) p ∈ firstOpen (tail a) := by
  rw [← Scheme.Hom.comp_apply,extendedCut,pullback.map,pullback.lift_snd,Scheme.Hom.comp_apply]
  change _ ∈ insertZero a ⁻¹ᵁ Proj.basicOpen (pieces a) (lin a (Pi.single (Fin.succ 0) 1)) ↔ _
  rw [insertZero,Proj.map_preimage_basicOpen,coneCut_succ]
  rfl

variable [CharZero F]

theorem hyperplane_in_range (ha : ∀ i, a i ≠ 0) :
    hyperplane a g ha ∈ Set.range (extendedCut a g) := by
  rw [extendedCut_range]
  unfold hyperplane
  erw [first_mem]
  exact not_not.mpr (cut_zero (extForm a g))

theorem doubleCut_in_range (ha : ∀ i, a i ≠ 0) :
    doubleCut a g ha ∈ Set.range (extendedCut a g) := by
  rw [extendedCut_range]
  unfold doubleCut
  erw [first_mem]
  apply not_not.mpr
  change cut (tail (extForm a g)) (cut (extForm a g) (x (extForm a g) 0)) = 0
  rw [cut_zero,map_zero]

theorem doubleCut_second (ha : ∀ i, a i ≠ 0) :
    pullback.snd g (projectBase a) (doubleCut a g ha) ∉
      Proj.basicOpen (pieces a) (lin a (Pi.single (Fin.succ 0) 1)) := by
  unfold doubleCut
  erw [coord_mem]
  apply not_not.mpr
  change cut (tail (extForm a g)) (cut (extForm a g) (x (extForm a g) (Fin.succ 0))) = 0
  rw [cut_succ,cut_zero]

theorem cut_proper_subset (ha : ∀ i, a i ≠ 0) [IsIntegral (pullback g (projectBase a))] :
    genericPoint ↥(pullback g (projectBase a)) ∉ Set.range (extendedCut a g) := by
  let := (Spec.preimage g).hom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have := domain (ext_ne a g ha)
  rw [extendedCut_range,not_not]
  have h := (first_mem a g (⊥ : PrimeSpectrum (R (extForm a g)))).mpr (first_ne _ (ext_ne a g ha))
  exact ((genericPoint_specializes _).map (pullback.snd g (projectBase a)).continuous).mem_open
    (firstOpen a).isOpen h

/-- The inclusion sends the chosen linear section of the smaller quadric
to precisely the double coordinate section, with no multiplicity. -/
theorem cut_image (ha : ∀ i, a i ≠ 0) :
    extendedCut a g (hyperplane (tail a) g (fun i => ha i.succ)) = doubleCut a g ha := by
  have := projectBase_geometricallyIntegral a ha
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst g (projectBase a))
  have ht : ∀ i, tail a i ≠ 0 := fun i => ha i.succ
  have := projectBase_geometricallyIntegral (tail a) ht
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst g (projectBase (tail a)))
  obtain ⟨p,hp⟩ := doubleCut_in_range a g ha
  have hc := one_in_divisor (extendedCut a g) (cut_proper_subset a g ha)
    (hyperplane_in_range a g ha) (hyperplane_codim a ha g) p
    (hp.symm ▸ doubleCut_codim a ha g)
  have hh := boundary_unique (tail a) g ht p hc
    (fun h => doubleCut_second a g ha (hp ▸ (second_mem a g p).mpr h))
  exact (congrArg (extendedCut a g) hh.symm).trans hp

theorem boundary_square (ha : ∀ i, a i ≠ 0) (y : ↥(pullback g (projectBase a)))
    (hy : Order.coheight y = 2) (he : pullback.snd g (projectBase a) y ∉ firstOpen a) :
    ∃ n : ℤ, prime 0 y = n • prime 0 (doubleCut a g ha) := by
  have := projectBase_geometricallyIntegral a ha
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst g (projectBase a))
  have ht : ∀ i, tail a i ≠ 0 := fun i => ha i.succ
  have := projectBase_geometricallyIntegral (tail a) ht
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst g (projectBase (tail a)))
  obtain ⟨p,rfl⟩ := (extendedCut_range a g y).mpr he
  have hc := one_in_divisor (extendedCut a g) (cut_proper_subset a g ha)
    (hyperplane_in_range a g ha) (hyperplane_codim a ha g) p hy
  obtain ⟨n,hn⟩ := spans_one (tail a) g ht p (by simpa using hc)
  have eq := congrArg (closedPush (extendedCut a g) 0) hn
  have h (t : ↥(pullback g (projectBase (tail a)))) :
      closedPush (extendedCut a g) 0 (prime 0 t) = prime 0 (extendedCut a g t) :=
    closedPush_single _ _ _ _
  rw [map_zsmul,h,h,cut_image a g ha] at eq
  exact ⟨n,eq⟩

#print axioms cut_image
#print axioms boundary_square
end Kap15.H4Coordinates.Cuts
end
