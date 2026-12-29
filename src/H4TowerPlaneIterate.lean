import H4TowerPlaneHyper

/-! # 任意回の一般超平面切断を同じ成分列で実現する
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
open H4.LM.Bertini H4.LM.Corrected H4.LM.Truncated H4.Stacks433.A3 H4.Stacks433.Cotangent
variable {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)} [Smooth p]

theorem Realized.sum {ι : Type*} {d : ℤ} (xs : List ι)
    (u v : ι → CH P 0) (h : ∀ i, Realized p d (u i) (v i)) :
    Realized p d (xs.map u).sum (xs.map v).sum := by
  induction xs with
  | nil => exact .zero
  | cons a xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact (h a).add ih

variable (W : Source p) (L : Line W.Y)

theorem ordinary (gen : Bertini.Generated L) (n : ℕ) :
    Realized p (Corrected.codim W + n) (powerTop W L n) (powerFirst W L n) := by
  induction n generalizing W with
  | zero =>
    simpa only [baseClass,correction,powerTop,powerFirst,pow_zero,AddMonoid.End.one_apply,zero_smul,zero_nsmul,add_zero,
      Nat.cast_zero] using Realized.src W (d:=Corrected.codim W) rfl
  | succ n ih =>
    obtain ⟨ds,cut⟩ := Bertini.cut (W:=W) gen
    obtain ⟨cs,hc,eq⟩ := section_sum 0 cut
    have top : powerTop W L (n+1) = (cs.map fun c => powerTop c.D (L.pull c.i) n).sum := by
      rw [powerTop,pow_succ]
      change sendAt 0 W ((c₁ W 0 L ^ n) (c₁ W 0 L _)) = _
      rw [eq,AddMonoidHom.map_list_sum,
        AddMonoidHom.map_list_sum,List.map_map,List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro c _
      have := c.closed
      change sendAt 0 W ((c₁ W 0 L ^ n) (prime 0 (Work.T06.point c))) = _
      rw [← show closedPush c.i 0 (prime 0 (genericPoint c.D.Y)) =
        prime 0 (Work.T06.point c) from closedPush_single _ _ _ _]
      exact Polar.through W c.D c.i c.overBase L 0 n _
    rw [top]
    refine Realized.adjust ?_ (eight_step W L n cut hc).symm
    apply Realized.sum
    intro c
    have gr : Corrected.codim c.D + n = Corrected.codim W + ↑(n+1 : ℕ) := by
      have := c.codim
      unfold Corrected.codim
      omega
    rw [← gr]
    exact ih c.D (L.pull c.i) (generated_pull gen c.i)

#print axioms Realized.sum
#print axioms ordinary
end H4.Stacks433.Plane
end
