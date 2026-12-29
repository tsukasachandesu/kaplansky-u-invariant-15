import H4Eq10Secant
import H4Eq10Union
import H4EulerSpreadParameter

/-! # 十四切断を比較点と指定点の被約サイクルの和として読む -/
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
open H4.Generic.Cycles.Low

theorem local_dimension [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] (z : X) :
    (Order.height z).toNat + (maximalIdeal (LocalRing z)).spanFinrank =
      (Order.height (genericPoint X)).toNat := by
  have := isRegularLocalRing_stalk_of_smooth p z
  have e : ((maximalIdeal (LocalRing z)).spanFinrank : ℕ∞) = Order.coheight z := by
    apply WithBot.coe_injective
    rw [← ringKrullDim_stalk_eq_coheight]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal
  have hn : Order.height z ≠ ⊤ := by rw [ResidueHeight.tr_point p]; simp
  rw [← Low.height_add p z,← e,ENat.toNat_add hn (by simp),ENat.toNat_natCast]

variable (W B : Source q) (b : B.Y ⟶ W.Y) [IsClosedImmersion b]
    {M : Line W.Y} {u : Axis → Values W.Y}
    (h : GeneralPosition (W.f ≫ₘ q) M d u c)
    (m : Marked u b) (dim : W.dim = B.dim + 14)

include h m dim in
theorem secant_free :
    ∀ z ∈ locus (secant (W.f ≫ₘ q) u c), Free (fun l => secant (W.f ≫ₘ q) u c l z) := by
  intro z hz
  have hm := hz
  rw [secant_union h.toGrid] at hm
  rcases hm with ha|hb
  · exact h.compare z (compare_pivot h.toGrid ha) hz
  have hv := h.pole_unit hb
  have hs : ∀ l, M.IsSection (pointEq u l) := fun l => h.regular (pointId l)
  obtain ⟨y,rfl⟩ := (m.scheme.support hs z).mpr hb
  have := isRegularLocalRing_stalk_of_smooth (W.f ≫ₘ q) (b y)
  have := isRegularLocalRing_stalk_of_smooth (B.f ≫ₘ q) y
  apply equations (b.stalkMap y).hom (b.stalkMap_surjective y) _
    ((m.scheme.ideal hs y).trans (point_span h.toGrid c hv))
  have r := local_dimension (W.f ≫ₘ q) (b y)
  have s := local_dimension (B.f ≫ₘ q) y
  rw [closed_height] at r
  unfold Source.dim at dim
  rw [show Fintype.card Compare = 14 by simp [Compare,Short]]
  change (maximalIdeal (LocalRing (b y))).spanFinrank = (maximalIdeal (LocalRing y)).spanFinrank + 14
  omega

include h m dim in
theorem secant_power [Infinite k] :
    letI := source_noetherian q W
    (c₁ W 8 M ^ 14) (prime 8 (genericPoint W.Y)) =
      reduced (comparison (W.f ≫ₘ q) u c) + prime 8 (b (genericPoint B.Y)) := by
  have := source_noetherian q W
  have hc : IsClosed (comparison (W.f ≫ₘ q) u c) := (closed_locus (s:=planeEq u) (L:=M) (fun l => h.regular (planeId l))).inter
    (closed_locus (h.lines_regular c))
  have hs : ∀ l, M.IsSection (pointEq u l) := fun l => h.regular (pointId l)
  have e : locus (pointEq u) = Set.range b := Set.ext fun z => (m.scheme.support hs z).symm
  have ht := single_power W (h.secant_regular c) (secant_free W B b h m dim)
  rw [show Fintype.card Compare = 14 by simp [Compare,Short],secant_union h.toGrid,
    reduced_union hc (closed_locus hs) (separate h.toGrid c),e,reduced_range] at ht
  exact ht

#print axioms secant_power
end H4.Stacks433.Eq10
end
