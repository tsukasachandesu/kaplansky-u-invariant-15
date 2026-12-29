import H4TowerEightLocalize
import H4TowerAffine

/-! # 一般ファイバーの生成元を全体、境界、七本の枠がある点に限る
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

variable [CharZero F] {q : Fin 15 → F} {a : Fin 10 → F}
    (g : Spec (.of E) ⟶ Spec (.of F))
    (ha : ∀ i, a i ≠ 0) (hd : IsSquare (-(∏ i, a i)))
    (s : SplitsThree (m:=8) q (tail a))
    (u : HasFrame (m:=7) q (Spec.preimage g).hom 6)

include ha hd s u

theorem affine_generation :
    Generates (A:=RingOf (extForm a g) firstForm) (HasSeven ((Spec.preimage g).hom ∘ q))
      (algebraMap E (RingOf (extForm a g) firstForm)) := by
  let p := (Spec.preimage g).hom
  let := p.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let d := extForm a g
  have hz := ext_ne a g ha
  obtain ⟨v,li,ho⟩ := u
  have hh : IsSquare (-(d 0 * ∏ i, tail d i)) := by
    have e : IsSquare (-(∏ i, d i)) := by
      have hsq := IsSquare.map p hd
      rw [map_neg,map_prod] at hsq
      exact hsq
    rw [Fin.prod_univ_succ] at e
    exact e
  have h := fiber_support (q:=p ∘ q) (a:=tail d) li ho (s.map p)
    (fun i => hz i.succ) (hz 0) hh
  exact Generates.iso h (Pencil.chartEquiv d).toRingEquiv
    (RingHom.ext fun x => (Pencil.chartEquiv d).commutes x)

theorem fiber_generation [IsIntegral (projective a)] [IsIntegral (pullback g (projectBase a))]
    [AlgebraicGeometry.IsNoetherian (pullback g (projectBase a))]
    (N : AddSubgroup (CH (pullback g (projectBase a)) 0))
    (gen : prime 0 (genericPoint ↥(pullback g (projectBase a))) ∈ N)
    (vert : ∀ y, pullback.snd g (projectBase a) y ≠ genericPoint (projective a) → prime 0 y ∈ N)
    (good : ∀ y, Holds (HasSeven q) (pullback.fst g (projectBase a) ≫ g) y → prime 0 y ∈ N) :
    ∀ y : ↥(pullback g (projectBase a)), prime 0 y ∈ N := by
  let j := firstChart a g
  apply generated_on j N
  · intro y hy
    apply vert y
    intro eq
    apply hy
    rw [show j = firstChart a g from rfl,firstChart_range,eq]
    obtain ⟨t,ht⟩ := first_nonempty a ha
    exact (genericPoint_specializes t).mem_open (firstOpen a).isOpen ht
  refine affine_generation g ha hd s u _ ?_ ?_
  · intro x hx
    exact ⟨prime 0 (j x),by rwa [goes_generic j x hx],openChow_prime j _ _⟩
  · intro x hx
    refine ⟨prime 0 (j x),good _ ?_,openChow_prime j _ _⟩
    refine (holds_over (P:=HasSeven q) j (pullback.fst g (projectBase a) ≫ g) x).mp ?_
    rw [← Category.assoc,show j = firstChart a g from rfl,chart_projection]
    intro L _ b
    have l := hx.holds L b
    unfold atPoint at l ⊢
    rw [← Category.assoc,Spec.preimage_comp]
    exact l

#print axioms affine_generation
#print axioms fiber_generation
end H4.Tower.Eight
end
