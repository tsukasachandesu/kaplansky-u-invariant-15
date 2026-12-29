import H4TowerEightPoints
import H4TowerOpen

/-! # 開部分での生成を閉補集合の素サイクルと合わせる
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

theorem generated_on (j : X ⟶ Y) [IsPreimmersion j] [Flat j]
    [AlgebraicGeometry.IsNoetherian Y] (N : AddSubgroup (CH Y 0))
    (off : ∀ y : Y, y ∉ Set.range j → prime 0 y ∈ N)
    (inside : ∀ x : X, prime 0 x ∈ N.map (openChow j 0)) :
    ∀ y : Y, prime 0 y ∈ N := by
  intro y
  by_cases hy : y ∈ Set.range j
  swap
  · exact off y hy
  obtain ⟨x,rfl⟩ := hy
  obtain ⟨b,hb,e⟩ := AddSubgroup.mem_map.mp (inside x)
  obtain ⟨z,hz⟩ := cl_surj 0 (prime 0 (j x) - b)
  have h : cl 0 (onOpen j z) = 0 := by
    rw [← openChow_cl,hz,map_sub,openChow_prime,e,sub_self]
  obtain ⟨w,hw,he⟩ := lift_open_relation j 0 _ h
  have eq : prime 0 (j x) = cl 0 (z-w) + b := by
    rw [map_sub,hw,sub_zero,hz,sub_add_cancel]
  rw [eq]
  refine N.add_mem (of_primes N _ ?_) hb
  intro t ht
  apply off t
  rintro ⟨p,rfl⟩
  have e : w (j p) = z (j p) := DFunLike.congr_fun he p
  exact ht (by rw [Finsupp.sub_apply,e,sub_self])

theorem goes_generic (j : Spec (.of A) ⟶ Y) [IsPreimmersion j] [Flat j]
    [IsIntegral Y] (x : Spec (.of A)) (hx : x.asIdeal = ⊥) :
    j x = genericPoint Y := by
  obtain ⟨t,ht⟩ := generalization_mem j (genericPoint_specializes (j x))
  have le : x ⤳ t := (PrimeSpectrum.le_iff_specializes (R:=A) x t).mp
    (show x.asIdeal ≤ t.asIdeal by rw [hx]; exact bot_le)
  exact (Specializes.antisymm (ht ▸ le.map j.continuous) (genericPoint_specializes _)).eq

theorem chart_projection {n : ℕ} (a : Fin (n+5) → F) (g : Spec (.of E) ⟶ Spec (.of F)) :
    (firstChart a g ≫ pullback.fst g (projectBase a)) =
      Spec.map (CommRingCat.ofHom (algebraMap E (RingOf (extForm a g) firstForm))) := by
  let := (Spec.preimage g).hom.toAlgebra
  unfold firstChart pullback.map
  rw [Category.assoc,Category.assoc,pullback.lift_fst,Category.comp_id,pullbackSpecIso_inv_fst,
    ← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun x => (firstBaseChange a E).commutes x)

#print axioms generated_on
#print axioms goes_generic
#print axioms chart_projection
end H4.Tower.Eight
end
