import H4TowerMiddlePoint
import H4TowerPerpFrame

/-! # 直交開の補集合で六本の方程式を抽出する

六平面上の六本の射影直線をそれぞれ同じ剰余体へ引き戻す。
斉次座標の比例定数は方程式が零であることから消える。
-/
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

open H4.Work.T17 H4.Generic.Cycles.Low H4.LM.BaseChange H4.Tower.Cayley
namespace Middle
open H4.Stacks433.EulerGeometry
variable {K L : Type} [Field K] [Field L] {X Y : Scheme.{0}} {r : ℕ}

local infixr:80 " ≫ₐ₃ " => CategoryStruct.comp

abbrev coords := Head.rest (Perp.packet plane)

theorem ray_row (t : S E ⟶ (bundle f).Y) {v : V → E}
    (hv : Homogeneous.Same (Homogeneous.row (PointCut.gamma E ∘ v))
      (Split.planeVector (t ≫ₐ₃ Split.project f))) :
    ∃ c : E, c ≠ 0 ∧ ∀ i : V,
      v i = c * EulerGeometry.atPoint (t ≫ₐ₃ Two.Ground.top f) (coords i) := by
  let a := Homogeneous.row (n:=14) (PointCut.gamma E ∘ v)
  let b := t ≫ₐ₃ Two.Ground.top f
  have e : Homogeneous.Same (Homogeneous.read (𝟙 (S E)) a)
      (Homogeneous.read b coords) := by
    rw [Homogeneous.read_id]
    have he : Homogeneous.read b coords = Split.planeVector (t ≫ₐ₃ Split.project f) := by
      change Head.rest (Homogeneous.read b (Homogeneous.read plane.edge
        (std plane.homogeneous))) = Head.rest (Homogeneous.read (t ≫ₐ₃ Split.project f)
          (std plane.homogeneous))
      rw [← Homogeneous.read_comp]
      unfold b
      rw [Category.assoc]
    rw [he]
    exact hv
  obtain ⟨c,hc,h⟩ := point_of_same _ _ _ _ e
  refine ⟨c,hc,fun i => ?_⟩
  rw [← h]
  apply (fieldIso E).injective
  rw [point_value]
  change _ = Homogeneous.read (𝟙 (S E)) a i (pt E)
  rw [Homogeneous.read_id]
  change constAt (𝟙 (S E)) (pt E) (v i) = _
  unfold constAt Segre.read
  rw [Scheme.Hom.id_appTop,Category.comp_id]
  rfl

theorem eval_pair (d : Y ⟶ X) (a : Y ⟶ Two.Ground.space.Y)
    (v : Homogeneous.Family X 14) (z : S L ⟶ Y)
    (hz : ¬ IsUnit (Perp.evalLine plane d a v (z (pt L)))) :
    (∑ i : V, EulerGeometry.atPoint (z ≫ₐ₃ d) (v i) *
      EulerGeometry.atPoint (z ≫ₐ₃ a) (coords i)) = 0 := by
  have e := not_ne_iff.mp (mt (point_unit z (Perp.evalLine plane d a v)).mp hz)
  have eq : Perp.evalLine plane d a v =
      ∑ i : V, EulerGeometry.read d (v i) * EulerGeometry.read a (coords i) := by
    funext y
    rw [Finset.sum_apply]
    rfl
  rw [eq,map_sum] at e
  simpa only [map_mul,point_comp] using e

/-- 固定した六平面の点に対する計算。直線の動かし方に依存しない。 -/
theorem read_rays {D : Y ⟶ X} {a : Y ⟶ Two.Ground.space.Y} {d : X ⟶ Gr.ground}
    (sq : IsPullback a D Two.Ground.space.f d) (v : Homogeneous.Family X 14)
    (w : S L ⟶ X) (off : ∀ y, D y = w (pt L) → ¬ IsUnit (Perp.evalLine plane D a v y))
    (u : S E ⟶ model f) (b : F →+* E) (e : (u ≫ₐ₃ Family.proj f) = Gr.Curve.arrow b)
    (j : E →+* L) (rel : (Gr.Curve.arrow j ≫ₐ₃ u ≫ₐ₃ Family.forget f) = w ≫ₐ₃ d) :
    ∃ m : Fin 6 → V → E, LinearIndependent E m ∧
      (∀ i k, Subform.B (b ∘ Kap15.coeff f) (m i) (m k) = 0) ∧
      ∀ i, (∑ l, EulerGeometry.atPoint w (v l) * j (m i l)) = 0 := by
  obtain ⟨m,li,ho,rays⟩ := Perp.model_rays u b e
  refine ⟨m,li,ho,fun i => ?_⟩
  obtain ⟨t,ht,eq⟩ := rays i
  obtain ⟨c,_,hc⟩ := ray_row f t eq
  let s := t ≫ₐ₃ Two.Ground.top f
  have he : (Gr.Curve.arrow j ≫ₐ₃ s) ≫ₐ₃ Two.Ground.space.f = w ≫ₐ₃ d := by
    unfold s
    rw [Category.assoc,Category.assoc,(Two.Ground.square f).w,← Category.assoc t,ht,rel]
  let z := sq.lift (Gr.Curve.arrow j ≫ₐ₃ s) w he
  have zd : z ≫ₐ₃ D = w := sq.lift_snd ..
  have za : z ≫ₐ₃ a = Gr.Curve.arrow j ≫ₐ₃ s := sq.lift_fst ..
  have h := eval_pair D a v z (off _ (congrArg (fun g : S L ⟶ X => g (pt L)) zd))
  rw [zd,za] at h
  calc
    _ = j c * ∑ l, EulerGeometry.atPoint w (v l) *
          EulerGeometry.atPoint (Gr.Curve.arrow j ≫ₐ₃ s) (coords l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hc,map_mul,eval_map,mul_left_comm]
    _ = 0 := by rw [h,mul_zero]

#print axioms ray_row
#print axioms eval_pair
#print axioms read_rays
end Middle
end H4.Stacks433.EightNine
end
