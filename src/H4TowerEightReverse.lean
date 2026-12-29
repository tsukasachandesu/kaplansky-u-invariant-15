import H4TowerEightProduct
import H4Work10CoordinatesFlag

/-! # 反対側の一般ファイバーに移した素サイクル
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
open H4.Generic H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.BaseChange
open Kap15.Index Kap15.Hilbert.OddSection

variable [IsIntegral Y] (v : X ⟶ Spec (.of F)) (s : Y ⟶ Spec (.of F))

abbrev reverseMap : fiber s v ⟶ total v s :=
  incl s v ≫ (pullbackSymmetry v s).inv

theorem reverse_hit (t : total v s) (ht : pullback.snd v s t = genericPoint Y) :
    t ∈ Set.range (reverseMap v s) := by
  let e := pullbackSymmetry v s
  have h : e.hom t ∈ Set.range (incl s v) := by
    rw [mem_range_iff,← Scheme.Hom.comp_apply,pullbackSymmetry_hom_comp_fst]
    exact ht
  obtain ⟨w,hw⟩ := h
  exact ⟨w,by rw [reverseMap,Scheme.Hom.comp_apply,hw,← Scheme.Hom.comp_apply,
    show (e.hom ≫ (pullbackSymmetry v s).inv) = 𝟙 _ from e.hom_inv_id]; rfl⟩

theorem reverse_chow (t : fiber s v) :
    other v s 0 (prime 0 (reverseMap v s t)) = prime 0 t := by
  change resCH s v 0 (closedPush _ 0 (QuotientAddGroup.mk (Finsupp.single _ 1))) = _
  rw [closedPush_single,resCH_mk,← Scheme.Hom.comp_apply,reverseMap,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  exact congrArg (cl 0) (onOpen_single (incl s v) t 1)

theorem reverse_square {g : F →+* E} {b : fiber s v ⟶ Spec (.of E)}
    (sq : IsPullback (pullback.snd (eta Y ≫ s) v) b v (Spec.map (CommRingCat.ofHom g))) :
    (reverseMap v s ≫ pullback.fst v s ≫ v) = b ≫ Spec.map (CommRingCat.ofHom g) := by
  rw [← sq.w,← Category.assoc]
  suffices (reverseMap v s ≫ pullback.fst v s) = pullback.snd (eta Y ≫ s) v by rw [this]
  simp [reverseMap,incl,H4.Generic.slice,pullback.map]

theorem reverse_frame {q : Fin 15 → F} {g : F →+* E} {b : fiber s v ⟶ Spec (.of E)}
    (sq : IsPullback (pullback.snd (eta Y ≫ s) v) b v (Spec.map (CommRingCat.ofHom g)))
    (w : fiber s v)
    (h : Holds (HasSeven q) (pullback.fst v s ≫ v) (reverseMap v s w)) :
    HasFrame (m:=7) (g ∘ q) (atPoint b w) 7 := by
  have t := (holds_over (reverseMap v s) _ w).mpr h
  rw [reverse_square v s sq] at t
  have z := t.get
  unfold atPoint at z
  rw [← Category.assoc,Spec.preimage_comp,Spec.preimage_map] at z
  exact z

#print axioms reverse_hit
#print axioms reverse_chow
#print axioms reverse_frame
end H4.Tower.Eight
end
