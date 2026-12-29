import H4Eq10Triple

/-! # 比較点と指定点の通常 Chow 類。二倍写像の単射性は用いない -/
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

variable [CharZero k] (W : Source q) {g : Y ⟶ W.Y} [IsClosedImmersion g]
    {M : Line W.Y} {u : Axis → Values W.Y}
    (h : GeneralPosition (W.f ≫ₘ q) M d u c)
    (eq : IsZeroScheme g (planeEq u))

include h eq in
theorem triple_power :
    letI := source_noetherian q W
    (c₁ W 8 M ^ 3) (reduced (Set.range g)) = reduced (comparison (W.f ≫ₘ q) u c) := by
  have := source_noetherian q W
  have := h.plane_smooth eq
  have hs : ∀ l, M.IsSection (planeEq u l) := fun l => h.regular (planeId l)
  have he : locus (planeEq u) = Set.range g := Set.ext fun z => (eq.support hs z).symm
  have eg : Plane.Equations g (planeEq u) := eq.ideal hs
  rw [comparison,he,reduced_inter (W.f ≫ₘ q) (closed_locus (h.lines_regular c)),
    reduced_sum g.isClosedMap.isClosed_range,map_sum]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨J,r,hr,base,gen,range,ker⟩ := piece W eg (supported g.isClosedMap.isClosed_range hz)
  have w := triple_piece W J r h ker base
  rwa [gen,range] at w

include h eq in
theorem fourth_power :
    letI := source_noetherian q W
    (c₁ W 8 M ^ 4) (reduced (Set.range g)) = 0 := by
  have := source_noetherian q W
  have := h.plane_smooth eq
  have eg : Plane.Equations g (planeEq u) := eq.ideal (L:=M) (fun l => h.regular (planeId l))
  rw [reduced_sum g.isClosedMap.isClosed_range,map_sum]
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨J,r,hr,base,gen,_,ker⟩ := piece W eg (supported g.isClosedMap.isClosed_range hz)
  have e : closedPush r 8 (prime 8 (genericPoint J.Y)) = prime 8 z := by
    rw [← gen]; exact closedPush_single r 8 _ 1
  rw [← e,← closed_power W J r base,axis_power W J r h ker,map_zero]

theorem compare_point (H : AddMonoid.End (CH X 8)) (x z u b : CH X 8)
    (double : (H^11) x = (2 : ℤ) • z) (triple : (H^3) z = u)
    (both : (H^14) x = u + b) : (H^3) z = b := by
  have e : (H^14) x = u + u := by
    rw [show (14:ℕ) = 3 + 11 by rfl,pow_add]
    change (H^3) ((H^11) x) = _
    rw [double,map_zsmul,
      triple,show (2 : ℤ) = (1 : ℤ) + 1 by rfl,add_zsmul,one_zsmul]
  exact triple.trans (add_left_cancel (e.symm.trans both))

#print axioms triple_power
#print axioms fourth_power
#print axioms compare_point
end H4.Stacks433.Eq10
end
