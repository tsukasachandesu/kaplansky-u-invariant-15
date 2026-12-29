import H4TowerPlaneIntegral
import H4TowerFlagParameter

/-! # 任意の拡大体上の点で普遍入射を同じ八つの式に戻す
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
open H4.LM.Bertini H4.Work.Moving
local infixr:80 " ≫ₛᶜ " => CategoryStruct.comp
namespace Axes
variable {T S : Scheme.{0}} {L : Line X} (A : Axes L) {g : Y ⟶ family X}
    (cut : Spread.IsZeroScheme g A.universal.eqs)

include cut in
theorem induced {W : Scheme.{0}} {r : T ⟶ family X} {b : W ⟶ Y} {j : W ⟶ T}
    (sq : IsPullback b j g r) :
    Spread.IsZeroScheme j (((A.pull (r ≫ₛᶜ π X)).turn (coord r)).eqs) := by
  intro D d
  have h : (∃ l : D ⟶ W, l ≫ₛᶜ j = d) ↔ (∃ u : D ⟶ Y, u ≫ₛᶜ g = d ≫ₛᶜ r) := by
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨l ≫ₛᶜ b,by rw [Category.assoc,sq.w,Category.assoc]⟩
    rintro ⟨u,e⟩
    exact ⟨sq.lift u d e,sq.lift_snd ..⟩
  rw [h,cut]
  refine forall_congr' fun i => forall_congr' fun t => ?_
  change EulerGeometry.read (d ≫ₛᶜ r) (A.universal.eqs i) t = 0 ↔ _
  rw [EulerGeometry.read_comp,A.equations_over]

/-- The same parameter over K on every point of the new base. -/
def constants (q : Z ⟶ T) (a : T ⟶ family S) (i : Param) := q.appTop (coord a i)

include cut in
/-- The universal incidence over the chosen parameter is the vanishing
scheme of exactly the translated equations on the given scalar extension. -/
theorem specialize [IsClosedImmersion g] (p : X ⟶ S) {d : Z ⟶ X} {q : Z ⟶ T} {f : T ⟶ S}
    (sq : IsPullback d q p f) (a : T ⟶ family S) (hp : a ≫ₛᶜ π S = f) :
    ∃ (W : Scheme.{0}) (j : W ⟶ Z) (b : W ⟶ Y), IsClosedImmersion j ∧
      IsPullback b (j ≫ₛᶜ q) (g ≫ₛᶜ AffineSpace.map Param p) a ∧
      Spread.IsZeroScheme j (((A.pull d).turn (constants q a)).eqs) := by
  let r := parameterOver d q a
  have h : r ≫ₛᶜ π X = d := AffineSpace.homOfVector_over ..
  have c : coord r = constants q a := coord_vector ..
  have left := IsPullback.of_hasPullback g r
  refine ⟨_,pullback.snd g r,pullback.fst g r,inferInstance,
    left.paste_vert (parameter_square p a sq hp),?_⟩
  have e := A.induced cut left
  rwa [h,c] at e
end Axes

#print axioms Axes.induced
#print axioms Axes.specialize
end H4.Stacks433.Plane
end
