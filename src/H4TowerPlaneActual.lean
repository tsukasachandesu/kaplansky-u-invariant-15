import H4TowerPlaneGeneral
import H4TowerPlaneSource
import H4EulerPolarSpace

/-! # 一般平面で基本類と一次補正を同じ滑らかな源に実現する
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
local infixr:80 " ≫ₛₜ " => CategoryStruct.comp
namespace Axes
variable {P : Scheme.{0}} [IsIntegral P]

theorem empty_power {p : P ⟶ Spec (.of k)} [Smooth p] (W : Source p)
    {L : Line W.Y} (A : Axes L) [IsEmpty Y] {i : Y ⟶ W.Y}
    (cut : Spread.IsZeroScheme i A.eqs) : c₁ W 0 L ^ 7 = 0 := by
  have := source_noetherian p W
  apply Polar.family_zero (n:=6) W.qp A.hv _ 0
  intro t
  by_contra! h
  have e : t ∈ Set.range i := by
    apply (cut.support (row_regular A.w A.v A.hw A.hv) t).mpr
    intro j
    refine Fin.cases ?_ (fun r => ?_) j
    · exact top_zero A.w A.x A.v A.quad t h
    · simpa [eqs,row] using h r
  obtain ⟨u,_⟩ := e
  exact IsEmpty.false u

variable {p : X ⟶ Spec (.of k)} [Smooth p] [IsIntegral X]
    {L : Line X} (A : Axes L)
    [CharZero (Extension k)]
    {q : P ⟶ Spec (.of (Extension k))} [Smooth q] (W : Source q)
    {d : W.Y ⟶ X} (sq : IsPullback d (W.f ≫ₛₜ q) p
      (Spec.map (CommRingCat.ofHom (inclusion k))))

include A sq in
theorem realize :
    let h := c₁ W 0 (L.pull d) ^ 7
    let a := prime 0 (genericPoint W.Y)
    h = 0 ∨ ∃ (B : Source q) (j : B.Y ⟶ W.Y), ∃ _ : IsClosedImmersion j,
      j ≫ₛₜ W.f = B.f ∧ W.dim = B.dim + 7 ∧
      (2 : ℤ) • closedPush j 0 (prime 0 (genericPoint B.Y)) = h a ∧
      ∃ u : CH W.Y 0,
        (2 : ℤ) • closedPush j 0 (Todd.t (tangentAt B 0) (prime 0 (genericPoint B.Y))) =
          h (Todd.t (tangentAt W 0) a) + (4 : ℤ) • u := by
  let C := A.chosen d (W.f ≫ₛₜ q)
  obtain ⟨Y,j,hj,cut,good⟩ := A.generic_plane sq
  rcases isEmpty_or_nonempty Y with empty | hn
  · exact Or.inl (empty_power W C cut)
  obtain ⟨hI,hs,hd⟩ := good hn
  let B : Source q := {
    Y := Y, f := j ≫ₛₜ W.f
    smooth := by rw [Category.assoc]; exact hs
    compact := by rw [Category.assoc]; infer_instance
    qp := by
      obtain ⟨r,b,hb,e⟩ := W.qp
      exact ⟨r,j ≫ₛₜ b,inferInstance,by rw [Category.assoc,e,Category.assoc]⟩ }
  exact Or.inr ⟨B,j,hj,rfl,hd,
    on_source W B j rfl hd C.w C.x C.v C.hw C.hx C.hv C.quad C.nz cut⟩
end Axes

#print axioms Axes.empty_power
#print axioms Axes.realize
end H4.Stacks433.Plane
end
