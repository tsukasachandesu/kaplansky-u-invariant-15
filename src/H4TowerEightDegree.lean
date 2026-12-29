import H4TowerEightReverse
import H4Work10DegreePush

/-! # 一般ファイバーと七本の枠に対する二つの次数計算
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

variable {g : F →+* E} {b : fiber s v ⟶ Spec (.of E)}
    (sq : IsPullback (pullback.snd (eta Y ≫ s) v) b v (Spec.map (CommRingCat.ofHom g)))
    [IsProper v] [IsProper b] (db : DivisorCriterion b)

include sq

theorem degree_full [CharZero F] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian (fiber s v)] [AlgebraicGeometry.IsNoetherian (total v s)]
    [Flat s] [LocallyOfFinitePresentation s] [GeometricallyIntegral s]
    (dv : DivisorCriterion v) (x : X) :
    cycleDegree b db (other v s 0 (prime 0 (liftPoint (pullback.fst v s) x))) =
      cycleDegree v dv (prime 0 x) := by
  let e := pullbackSymmetry v s
  let j := reverseMap v s
  have : Flat (incl s v) := by
    have : Flat (eta Y) := flatStalk Y _
    rw [H4.Generic.Cycles.factorization]
    infer_instance
  have : Flat j := by unfold j reverseMap; infer_instance
  have : IsPreimmersion j := by unfold j reverseMap; infer_instance
  have hj : (j ≫ pullback.fst v s) = pullback.snd (eta Y ≫ s) v := by
    simp [j,reverseMap,incl,H4.Generic.slice,pullback.map]
  have eq : other v s 0 (prime 0 (liftPoint (pullback.fst v s) x)) =
      cl 0 (pullCycle (pullback.snd (eta Y ≫ s) v) (Finsupp.single x 1)) := by
    change resCH s v 0 (closedPush e.hom 0 (QuotientAddGroup.mk (Finsupp.single _ 1))) = _
    rw [closedPush_single,resCH_mk,← hj,← pull_comp,pull_eq (pullback.fst v s)]
    change cl 0 (H4.Generic.Cycles.restrict s v _) =
      cl 0 (pullCycle j (Finsupp.mapDomain _ _))
    rw [Finsupp.mapDomain_single]
    apply congrArg (cl 0)
    ext t
    rw [restrict_apply,pull_pre]
    have he := closedCycle_apply e.hom (Finsupp.single (liftPoint (pullback.fst v s) x) 1)
      (e.inv (incl s v t))
    rw [← Scheme.Hom.comp_apply,e.inv_hom_id] at he
    change Finsupp.mapDomain _ (Finsupp.single _ (1:ℤ)) (incl s v t) =
      Finsupp.single _ (1:ℤ) (j t) at he
    rw [Finsupp.mapDomain_single] at he
    exact he
  rw [eq]
  exact field_degree sq dv db _

omit [IsProper v] in
theorem degree_seven [CharZero E] {q : Fin 15 → F} (hq : ∀ i, q i ≠ 0)
    (idx : IndexBound E 3 (EvenAlg (g ∘ q)))
    (t : total v s) (h : Holds (HasSeven q) (pullback.fst v s ≫ v) t) :
    (8 : ℤ) ∣ cycleDegree b db (other v s 0 (prime 0 t)) := by
  by_cases ht : pullback.snd v s t = genericPoint Y
  swap
  · rw [other_vertical _ _ _ _ ht,map_zero]
    exact dvd_zero _
  obtain ⟨w,rfl⟩ := reverse_hit _ _ _ ht
  have hw := reverse_frame v s sq w h
  have hd : 8 ∣ fieldDegree (atPoint b w) :=
    frame_dvd (m:=7) (k:=7) (a:=g ∘ q)
      (fun i => (map_ne_zero g).mpr (hq i)) idx _ hw (by decide)
  rw [point_degree] at hd
  rw [reverse_chow]
  change (8 : ℤ) ∣ cycleDegree b db (QuotientAddGroup.mk (Finsupp.single w 1))
  rw [cycleDegree_single,mul_one]
  exact_mod_cast hd

#print axioms degree_full
#print axioms degree_seven
end H4.Tower.Eight
end
