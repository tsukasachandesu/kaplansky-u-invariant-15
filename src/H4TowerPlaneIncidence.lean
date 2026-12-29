import H4TowerPlaneBase
import H4TowerPlaneActual
import H4TowerPlaneSplit
import H4TowerPlaneChange

/-! # 源上の六平面の射影束で一般入射を切る -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Rational
namespace H4.Stacks433.Plane
local infixr:80 " ≫ᵢ₉ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F : Type} [Field F]

/-- 指定した基底変換に対し、実際の超平面束の七乗を二つの次数で同時に計算する。 -/
theorem incidence (f : K₀ →+* F) (p : Pairs (Kap15.coeff f) 0 7) (W : Source (proj f))
    (W' : Source (proj ((Axes.inclusion F).comp f))) {u : W'.Y ⟶ W.Y}
    (sq : IsPullback u W'.f W.f (modelMap f (Axes.inclusion F) rfl)) :
    let g := (Axes.inclusion F).comp f
    letI := charZero_stage g
    let V := composite W' (crossed (bundle g) W')
    let L := (hyperplane g).pull (EulerGeometry.across (bundle g) W')
    let h := c₁ V 0 L ^ 7
    let a := prime 0 (genericPoint V.Y)
    Bertini.Generated L ∧
      (h = 0 ∨ ∃ (B : Source (proj g)) (i : B.Y ⟶ V.Y), ∃ _ : IsClosedImmersion i,
        i ≫ᵢ₉ V.f = B.f ∧ V.dim = B.dim + 7 ∧
        (2 : ℤ) • closedPush i 0 (prime 0 (genericPoint B.Y)) = h a ∧
        ∃ z : CH V.Y 0, (2 : ℤ) • closedPush i 0 (TowerNine.firstClass g B) =
          h (TowerNine.firstClass g V) + (4 : ℤ) • z) := by
  have := charZero_stage f
  let g := (Axes.inclusion F).comp f
  have := charZero_stage g
  let D := composite W (crossed (bundle f) W)
  let V := composite W' (crossed (bundle g) W')
  let A := (splitAxes f p).pull (EulerGeometry.across (bundle f) W)
  obtain ⟨d,pb,e⟩ := cross_square f (Axes.inclusion F) W W' sq
  have s : IsPullback d (V.f ≫ᵢ₉ proj g) (D.f ≫ᵢ₉ proj f)
      (Spec.map (CommRingCat.ofHom (Axes.inclusion F))) := by
    change IsPullback d (((crossed (bundle g) W').f ≫ᵢ₉ W'.f) ≫ᵢ₉ proj g)
      (((crossed (bundle f) W).f ≫ᵢ₉ W.f) ≫ᵢ₉ proj f) _
    rw [Category.assoc,Category.assoc]
    exact pb
  have gen : Bertini.Generated (((hyperplane f).pull (EulerGeometry.across (bundle f) W)).pull d) :=
    ⟨Fin 14,inferInstance,(A.pull d).full,(A.pull d).full_regular,(A.pull d).full_spans⟩
  have cut := A.realize V s
  rw [e] at gen cut
  exact ⟨gen,cut⟩

#check incidence
#print axioms incidence
end H4.Stacks433.Plane
end
