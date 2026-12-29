import H4Eq10Marked
import H4Eq10Directions
import H4Eq10Fixed
import H4Eq10Avoid

/-! # 一つの旗体上で平面と比較点を同時に選ぶ -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {L : Line X}
    {d : Fin 8 → k} {a : Axis → Values X} {i : Y ⟶ X}
open Transverse

def lines (p : X ⟶ Spec (.of k)) (a : Axis → Values X) (c : Fin 3 → k) (l : Fin 3) :
    Values X := fun z => line (fun j => a j z) (κ p z ∘ c) l

def secant (p : X ⟶ Spec (.of k)) (a : Axis → Values X) (c : Fin 3 → k) :
    Compare → Values X := Sum.elim (a ∘ keep 0) (lines p a c)

structure GeneralPosition (p : X ⟶ Spec (.of k)) (L : Line X) (d : Fin 8 → k)
    (a : Axis → Values X) (c : Fin 3 → k) : Prop extends Grid p L d a where
  plane : ∀ (j : Fin 4) (z : X), IsUnit (a (ax j) z) →
    (∀ l, ¬ IsUnit (a (keep j l) z)) → Free (fun l => a (keep j l) z)
  compare : ∀ z, IsUnit (a (ax 0) z) → (∀ l, ¬ IsUnit (secant p a c l z)) →
    Free (fun l => secant p a c l z)

theorem Marked.move (h : Marked a i) (d : Fin 8 → k) (p : X ⟶ Spec (.of k)) (t : Param → k) :
    Marked ((motion d).sections p a t) i := by
  intro T r
  rw [h]
  apply forall_congr'
  intro z
  let u := (r.stalkMap z).hom
  let m := κ p (r z)
  let w := fun j => a j (r z)
  change (∀ j, j ≠ ay 0 → (u ∘ w) j = 0) ↔
    ∀ j, j ≠ ay 0 → (u ∘ Eq10.move (m ∘ d) w (m ∘ t)) j = 0
  rw [move_map,pole_iff]

theorem choose_grid [CharZero k] [Smooth p] [TopologicalSpace.NoetherianSpace X]
    (h : Grid p L d a) (m : Marked a i) :
    ∃ b c, GeneralPosition p L d b c ∧ Marked b i := by
  let C (j : Fin 4) := (planeRows d j).transverse p a (ax j)
  have g := General.all C (fun j => (planeRows d j).general p h.regular (full_plane d j))
  obtain ⟨t,ht,hc⟩ := g.choose_pair ((compareRows d).general p h.regular (full_compare d))
  let b := (motion d).sections p a t
  have e : (compareRows d).sections p a t = secant p b (cAt t) := by
    funext l z
    rcases l with l|l <;> rfl
  refine ⟨b,cAt t,⟨⟨(motion d).regular p h.regular t,?_,?_⟩,ht,?_⟩,m.move d p t⟩
  · exact fun z => move_spans (κ p z ∘ d) _ (κ p z ∘ t) (h.spans z)
  · exact fun z => (move_quad (κ p z ∘ d) (fun j => a j z) (κ p z ∘ t)).trans (h.relation z)
  · unfold LinearRows.transverse at hc
    rw [e] at hc
    exact hc

#print axioms choose_grid
end H4.Stacks433.Eq10
end
