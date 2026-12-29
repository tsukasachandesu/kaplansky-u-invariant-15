import H4TowerPerpOpen
import H4TowerMiddleSource

/-! # 整除性が破れれば、全ての動く一次形式に対して直交する悪い閉点がある -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.Two.Ground.TopNumbers
open H4.Work.T09 H4.Work.T09.Direct H4.FlagTests
namespace H4.Stacks433.EightNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

open H4.Work.T17 H4.Generic.Cycles.Low H4.LM.BaseChange
open H4.Tower.Cayley
namespace Middle

local infixr:80 " ≫ₚ " => CategoryStruct.comp
variable (W : Source (Family.proj f))
local instance : AlgebraicGeometry.IsNoetherian W.Y := source_noetherian _ W
variable (r : ℕ)

abbrev projection := (total f W r).f ≫ₚ Family.proj f
abbrev rays := crossed (bundle f) (total f W r)
abbrev toRays : (rays f W r).Y ⟶ Two.Ground.space.Y :=
  EulerGeometry.across (bundle f) (total f W r) ≫ₚ Two.Ground.top f

def annihilates (v : Homogeneous.Family (total f W r).Y 14) (x : (total f W r).Y) : Prop :=
  ∀ y : (rays f W r).Y, (rays f W r).f y = x →
    ¬IsUnit (Perp.evalLine plane (rays f W r).f (toRays f W r) v y)

theorem closed_obstruction (x : CH W.Y 0) (bad : ¬ (8:ℤ) ∣
    number f W r (polynomial f W r (pullB (space W.qp r) 0 x)))
    (v : Homogeneous.Family (total f W r).Y 14) (hv : ∀ i, (line W.qp r).IsSection (v i)) :
    ∃ y : (total f W r).Y, IsClosed ({y} : Set (total f W r).Y) ∧
      ¬ 8 ∣ fieldDegree (IndexDegree.atPoint (projection f W r) y) ∧ annihilates f W r v y := by
  have := charZero_stage f
  have := source_noetherian _ (total f W r)
  let P := total f W r
  let A := rays f W r
  let a := toRays f W r
  have c : Fiber.Charts (projection f W r) A.f (Work.T06.frames (Two.Ground.line.pull a)) 5 := by
    unfold a toRays
    rw [Line.pull_comp]
    exact across_charts (bundle f) P (hyperplane f) (atlas f)
  have sq : IsPullback a A.f Two.Ground.space.f (P.f ≫ₚ Family.forget f) :=
    (across_square (bundle f) P).paste_horiz (Two.Ground.square f)
  obtain ⟨U,mem,off⟩ := Perp.active_open P.qp A sq c hv
  let b := pullB (space W.qp r) 0 x
  have e : polynomial f W r = Perp.topAction P.qp A (Two.Ground.line.pull a) (line W.qp r) 0 := by
    unfold a toRays
    rw [Line.pull_comp]
    rfl
  have z : openChow U.ι 0 (polynomial f W r b) = 0 := by rw [e]; exact off 0 b
  by_contra h
  apply bad
  refine degree_off (projection f W r) _ U.ι 8 ?_ _ z
  intro y hy hu
  rw [Scheme.Opens.range_ι] at hu
  have ann : annihilates f W r v y := fun w hw e => hu ((mem y).mpr ⟨w,hw,e⟩)
  have d : 8 ∣ fieldDegree (IndexDegree.atPoint (projection f W r) y) :=
    not_not.mp fun ne => h ⟨y,hy,ne,ann⟩
  exact_mod_cast d

theorem bad_plane (b : F →+* E) (j : ℕ) (hj : j = 3 ∨ j = 4) (x : CH (model f) 0)
    (bad : ¬ (8:ℤ) ∣ degreeOn f (Two.Ground.U f j x)) :
    ∃ W : Source (Family.proj (b.comp f)),
      Order.height (modelMap f b rfl W.image) = j ∧
      ∀ v : Homogeneous.Family (total (b.comp f) W (6-j)).Y 14,
        (∀ i, (line W.qp (6-j)).IsSection (v i)) →
        ∃ y : (total (b.comp f) W (6-j)).Y, IsClosed ({y} : Set _) ∧
          ¬ 8 ∣ fieldDegree (IndexDegree.atPoint (projection (b.comp f) W (6-j)) y) ∧
          annihilates (b.comp f) W (6-j) v y := by
  obtain ⟨W,ht,h⟩ := bad_source f b j x bad
  refine ⟨W,ht,closed_obstruction _ W _ (prime 0 (genericPoint W.Y)) ?_⟩
  rw [number_push _ _ _ (by omega),show 6-(6-j) = j by omega]
  rcases hj with rfl|rfl <;> norm_num <;> exact h

#print axioms closed_obstruction
#print axioms bad_plane
end Middle
end H4.Stacks433.EightNine
end
