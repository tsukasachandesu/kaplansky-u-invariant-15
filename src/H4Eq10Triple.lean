import H4Eq10Descend
import H4Eq10Closed

/-! # 平面の各成分の三重切断を押し、四重切断を押す前に消す -/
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
open EulerGeometry.Spread Transverse
variable {c : Fin 3 → k}
open LocalCut Hironaka H4.Work.T17 H4.LM.BaseChange
open scoped Classical
open H4.Work.T06
variable {ι : Type} {P : Scheme.{0}} {q : P ⟶ Spec (.of k)}

variable [CharZero k] (W J : Source q) (r : J.Y ⟶ W.Y) [IsClosedImmersion r]
    {M : Line W.Y} {u : Axis → Values W.Y}
    (h : GeneralPosition (W.f ≫ₘ q) M d u c) (eq : Plane.Equations r (planeEq u))

include h eq in
theorem axis_power :
    (c₁ J 8 (M.pull r) ^ 4) (prime 8 (genericPoint J.Y)) = 0 := by
  have gen (z : J.Y) : ∃ j, IsUnit (restricted r (u ∘ ax) j z) := by
    obtain ⟨j,hj⟩ := h.pivot (on_plane eq z)
    exact ⟨j,hj.map (r.stalkMap z).hom⟩
  have w := vanishing_power J (s:=restricted r (u ∘ ax)) (M:=M.pull r)
    (fun j => section_read (h.regular (ax j)) r) gen
  rwa [Fintype.card_fin] at w

theorem pole_power (b : J.Y ⟶ W.Y) (h : Grid (W.f ≫ₘ q) M d u) (m : Marked u b) :
    c₁ J 8 (M.pull b) (prime 8 (genericPoint J.Y)) = 0 := by
  have gen (z : J.Y) : ∃ j : Fin 1, IsUnit (EulerGeometry.read b (u (ay 0)) z) := by
    have hz : b z ∈ locus (pointEq u) :=
      fun j unit => (unit.map (b.stalkMap z).hom).ne_zero (m.scheme.zero j z)
    exact ⟨0,(h.pole_unit hz).map (b.stalkMap z).hom⟩
  have w := vanishing_power J (s:=fun _ : Fin 1 => EulerGeometry.read b (u (ay 0))) (M:=M.pull b)
    (fun _ => section_read (h.regular (ay 0)) b) gen
  rwa [Fintype.card_fin,pow_one] at w

include h eq in
theorem triple_piece (base : r ≫ₘ W.f = J.f) :
    letI := source_noetherian q W
    (c₁ W 8 M ^ 3) (prime 8 (r (genericPoint J.Y))) =
      reduced (Set.range r ∩ locus (lines (W.f ≫ₘ q) u c)) := by
  have := source_noetherian q W
  have := source_noetherian q J
  let s := lines (W.f ≫ₘ q) u c
  have hs := h.lines_regular c
  have hr : ∀ j, (M.pull r).IsSection (restricted r s j) := fun j => section_read (hs j) r
  have hd := single_power J hr (compare_free h eq)
  rw [Fintype.card_fin] at hd
  have bij : Set.BijOn r (locus (restricted r s)) (Set.range r ∩ locus s) := by
    rw [locus_restricted]
    exact ⟨fun x hx => ⟨⟨x,rfl⟩,hx⟩,r.injective.injOn,by rintro _ ⟨⟨z,rfl⟩,hz⟩; exact ⟨z,hz,rfl⟩⟩
  have im := reduced_image r (closed_locus hr) (r.isClosedMap.isClosed_range.inter (closed_locus hs)) bij
  rw [← hd,closed_power W J r base] at im
  have e : closedPush r 8 (prime 8 (genericPoint J.Y)) = prime 8 (r (genericPoint J.Y)) :=
    closedPush_single r 8 _ 1
  rw [e] at im
  exact im

#print axioms triple_piece
end H4.Stacks433.Eq10
end
