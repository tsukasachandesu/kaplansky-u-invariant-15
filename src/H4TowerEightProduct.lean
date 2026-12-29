import H4TowerEightAbove

/-! # 二次曲面と六平面の積上での素サイクルの生成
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
variable {V : Scheme.{0}} [CharZero F]
    (v : V ⟶ Spec (.of F)) {q : Fin 15 → F} {a : Fin 10 → F}
    [IsIntegral (projective a)] [GeometricallyIntegral (projectBase a)]
    [Flat (projectBase a)] [LocallyOfFinitePresentation (projectBase a)]
    [QuasiCompact (projectBase a)]

/-- Noether 帰納法は像の閉包だけで行う。閉包上では次数を固定しない。 -/
theorem product_generation [AlgebraicGeometry.IsNoetherian V]
    (ha : ∀ i, a i ≠ 0) (hd : IsSquare (-(∏ i, a i))) (s : SplitsThree (m:=8) q (tail a))
    (frame : ∀ (K : Type) [Field K] (x : Spec (.of K) ⟶ V),
      HasFrame (m:=7) q (Spec.preimage (x ≫ v)).hom 6)
    (N : AddSubgroup (CH (total v (projectBase a)) 0))
    (gen : ∀ x, prime 0 (liftPoint (pullback.fst v (projectBase a)) x) ∈ N)
    (vert : ∀ z, pullback.snd v (projectBase a) z ≠ genericPoint (projective a) → prime 0 z ∈ N)
    (good : ∀ z, Holds (HasSeven q) (pullback.fst v (projectBase a) ≫ v) z → prime 0 z ∈ N)
    (t : total v (projectBase a)) : prime 0 t ∈ N := by
  let Y := projective a
  let r := projectBase a
  let π := pullback.fst v r
  let supp : total v r → Closeds V := fun y => Closeds.closure {π y}
  induction t using (InvImage.wf supp wellFounded_lt).induction with
  | h t ih =>
    obtain ⟨D,i,hD,hi,hx⟩ := H4.LM.existsIntegralClosure (π t)
    let j := overDivisor v r i
    let k := incl (i ≫ v) r
    let R := N.comap (closedPush j 0)
    let g := eta D ≫ i ≫ v
    have : AlgebraicGeometry.IsNoetherian (total (i ≫ v) r) := by
      have := Diagonal.noeth π
      exact Diagonal.noeth j
    have : AlgebraicGeometry.IsNoetherian (fiber (i ≫ v) r) := Diagonal.noeth (pullback.fst g r)
    have : IsIntegral (fiber (i ≫ v) r) :=
      GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (pullback.fst g r)
    have : Flat k := by
      have : Flat (eta D) := flatStalk D _
      rw [show k = incl (i ≫ v) r from rfl,H4.Generic.Cycles.factorization]
      infer_instance
    have step (y) : prime 0 y ∈ R ↔ prime 0 (j y) ∈ N := by
      change closedPush j 0 (QuotientAddGroup.mk (Finsupp.single y 1)) ∈ N ↔ _
      rw [closedPush_single]; rfl
    obtain ⟨y,hy⟩ := (over_range v r i t).mpr ⟨_,hx⟩
    rw [← hy]
    apply (step y).mp
    apply generated_on k R _ _ y
    · intro z hz
      apply (step z).mpr
      apply ih (j z)
      have sl : π (j z) < π t := by
        rw [← hx,show π (j z) = _ from over_fst v r i z]
        exact (closed_lt_iff i).mpr (strict_generic fun he => hz ((mem_range_iff _ _ z).mpr he))
      exact lt_of_le_not_ge (specializes_iff_closure_subset.mp sl.le)
        (fun h => sl.not_ge (specializes_iff_closure_subset.mpr h))
    · have lift (z : fiber (i ≫ v) r) (h : prime 0 (above v r i z) ∈ N) :
          prime 0 z ∈ R.map (openChow k 0) :=
        ⟨prime 0 (k z),(step _).mpr h,openChow_prime k _ z⟩
      have e : HasFrame (m:=7) q (Spec.preimage g).hom 6 := by
        have f := frame D.functionField (eta D ≫ i)
        rw [Category.assoc] at f
        exact f
      refine fiber_generation g ha hd s e _ (lift _ ?_) (fun z hz => lift z ?_)
        (fun z hz => lift z ?_)
      · rw [above_generic]
        exact gen _
      · apply vert
        rwa [← Scheme.Hom.comp_apply,above_snd]
      · apply good
        refine (holds_over (P:=HasSeven q) (above v r i) (π ≫ v) z).mp ?_
        rw [show π = pullback.fst v r from rfl,above_base]
        exact hz

#print axioms product_generation
end H4.Tower.Eight
end
