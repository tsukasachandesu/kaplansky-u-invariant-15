import H4Work03NormImage
import H4FlagPlaneProduct
import H4CommonComponents

/-! # 射影直線との積の次元

有理点の上の切断の一般点で、平坦射の余次元公式を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
namespace H4.Work.T03
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {k : Type} [Field k] {X Y S T W : Scheme.{0}}

open H4.Work.FlagProbe.Plane H4.Work.T04.Hyperplane H4.Work.T10 H4.CommonField

theorem edge_one (k : Type) [Field k] : Order.coheight (edge k 0) = 1 := by
  obtain ⟨s,hs⟩ := tautological k 1 (Fin.last 1)
  have lt : edge k 0 < eta k 1 := by
    refine ⟨genericPoint_specializes _,fun h => ?_⟩
    exact avoid_last k 0 (eta k 0) (h.mem_open (lastOpen k 0).isOpen (meets k 0))
  have adj : edge k 0 ⋖ eta k 1 := by
    apply Flag.cover_of_colength lt (a:=s.eqn (edge k 0))
    · rw [← maximal k s hs]
      exact Ideal.subset_span (Set.mem_singleton _)
    · rw [multiplicity k s hs]; decide
  rw [Low.graded_of_finiteType (projectiveMap k 1) _ _ adj,Curve.generic_height,zero_add]

theorem line_height [IsIntegral Y] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [IsIntegral (pullback p (projectiveMap k 1))] :
    Order.height (genericPoint ↥(pullback p (projectiveMap k 1) : Scheme.{0})) =
      Order.height (genericPoint Y) + 1 := by
  have := projectiveMap_proper k 1
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let π := projectiveMap k 1
  let r := pullback.snd p π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian r
  obtain ⟨s,hs,he⟩ := H4.Work.FlagProbe.Plane.rational k 1
  let j := rowSection k p π s hs
  let t := j (genericPoint Y)
  have e : r t = edge k 0 := by
    unfold t j
    rw [← Scheme.Hom.comp_apply,row_snd,Scheme.Hom.comp_apply]
    exact he _
  have hg : fiberGeneric r t := by
    intro w h hw
    have m : w ∈ Set.range (pullback.fst r s) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨p (genericPoint Y),(he _).trans (hw.trans e).symm⟩
    obtain ⟨v,hv⟩ := m
    let a := (row_square k p π s hs).isoPullback
    have eq : j (a.inv v) = w := by
      rw [← Scheme.Hom.comp_apply,show CategoryStruct.comp a.inv j = pullback.fst r s from
        (row_square k p π s hs).isoPullback_inv_fst]
      exact hv
    exact (Specializes.antisymm h (eq ▸ (genericPoint_specializes (a.inv v)).map j.continuous)).eq
  rw [← Low.height_add (r ≫ π) t,coheight_generic r t hg,e,edge_one]
  exact congrArg (· + 1) (height_closed j _).symm

#print axioms line_height
end H4.Work.T03
end
