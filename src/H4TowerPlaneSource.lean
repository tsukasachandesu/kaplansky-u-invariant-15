import H4TowerPlaneRows
import H4TowerPlaneRelative
import H4EulerBelow

/-! # 同じ平面切断で一次補正と基本類を計算する
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open H4.LM.Bertini
variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]
    (W Z : Source p) (i : Z.Y ⟶ W.Y) [IsClosedImmersion i]
    (base : CategoryStruct.comp i W.f = Z.f)
    (dim : (Order.height (genericPoint W.Y)).toNat =
      (Order.height (genericPoint Z.Y)).toNat + 7)
    {L : Line W.Y} (w : Values W.Y) (x v : Fin 7 → Values W.Y)
    (hw : L.IsSection w) (hx : ∀ j, L.IsSection (x j)) (hv : ∀ j, L.IsSection (v j))
    (quad : ∀ t : W.Y, (∑ j, x j t * v j t) + w t ^ 2 = 0)
    (nz : ∀ t : W.Y, (∀ j, ¬ IsUnit (v j t)) → ∃ j, IsUnit (x j t))
    (cut : Spread.IsZeroScheme i (row w v))

include base dim hw hx hv quad nz cut in
/-- Same seven coordinates, same closed subscheme, both integral formulas.
The primary correction is the relative class over the given base. -/
theorem on_source :
    let h := c₁ W 0 L ^ 7
    let a := prime 0 (genericPoint W.Y)
    let b := prime 0 (genericPoint Z.Y)
    (2 : ℤ) • closedPush i 0 b = h a ∧
      ∃ u : CH W.Y 0,
        (2 : ℤ) • closedPush i 0 (Todd.t (tangentAt Z 0) b) =
          h (Todd.t (tangentAt W 0) a) + (4 : ℤ) • u := by
  have := source_noetherian p W
  have eq : (c₁ W 0 L ^ 7) (prime 0 (genericPoint W.Y)) =
       (2 : ℤ) • closedPush i 0 (prime 0 (genericPoint Z.Y)) :=
    row_class w x v hw hv quad nz cut W.qp dim 0
  obtain ⟨u,hu⟩ := first_four W Z i base dim (row_regular w x hw hx) (row_regular w v hw hv)
    (row_spans w x v hw hv nz cut) (cut.ideal (row_regular w v hw hv))
    (row_polar w x v quad) (divisorCriterion_closed i)
  rw [properPush_eq_closedPush,← eq,← (tangent_move 0 W L 7 _).1] at hu
  exact ⟨eq.symm,u,hu⟩

#print axioms on_source
end H4.Stacks433.Plane
end
