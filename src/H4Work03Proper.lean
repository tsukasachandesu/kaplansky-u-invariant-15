import H4Work03ProperCancel
import H4Work03ProperLine

/-! # A1・A2　通常の固有順像と主因子

等次元の公式を射影直線との積上の二つのグラフに使う。
一つのグラフを作るのに必要なのはその一般点と剰余体の比較だけである。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
namespace H4.Work.T03
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {k : Type} [Field k] {X Y S T W : Scheme.{0}}

open H4.LM.Truncated
local infixr:80 " ≫ₚ " => CategoryStruct.comp

theorem curve_dominant [IsIntegral X] [IsIntegral Y] [CompactSpace Y]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] (f : X ⟶ Y) [IsProper f] [IsDominant f]
    (u : (LocalRing (genericPoint X))ˣ) (z : Z X) (hz : DivOf (genericPoint X) u z)
    (dim : Order.height (f (genericPoint X)) + 1 = Order.height (genericPoint X)) :
    directImage f z = 0 := by
  have := projectiveMap_proper k 1
  let π := pullback.fst p (projectiveMap k 1)
  let g := pullback.snd p (projectiveMap k 1)
  let r := pullback.fst f π
  let q := pullback.snd f π
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : AlgebraicGeometry.IsNoetherian (pullback p (projectiveMap k 1)) := ⟨⟩
  have : AlgebraicGeometry.IsNoetherian (pullback f π) := ⟨⟩
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian π
  have sq : IsPullback r q f π := .of_hasPullback _ _
  refine graph_cancel p f r q π sq.w g (sq.paste_vert (.of_hasPullback _ _)) _ ?_ u z hz
  rw [line_height p,← generic_eq f,dim]

theorem curve_image [IsIntegral X] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [IsProper f] [QuasiCompact (f ≫ₚ p)]
    (u : (LocalRing (genericPoint X))ˣ) (z : Z X) (hz : DivOf (genericPoint X) u z)
    (dim : Order.height (f (genericPoint X)) + 1 = Order.height (genericPoint X)) :
    directImage f z = 0 := by
  have := image_integral f
  have : IsProper (f.toImage ≫ₚ f.imageι) := by rw [f.toImage_imageι]; infer_instance
  have := IsProper.of_comp f.toImage f.imageι
  have := QuasiCompact.compactSpace_of_compactSpace (f ≫ₚ p)
  have : CompactSpace f.image := by
    constructor
    rw [← Set.range_eq_univ.mpr f.toImage.surjective]
    exact isCompact_range f.toImage.continuous
  have hd : Order.height (f.toImage (genericPoint X)) + 1 = Order.height (genericPoint X) := by
    rw [height_closed f.imageι,← Scheme.Hom.comp_apply,f.toImage_imageι,dim]
  have h := curve_dominant (f.imageι ≫ₚ p) f.toImage u z hz hd
  rw [← f.toImage_imageι,directImage_comp,AddMonoidHom.comp_apply,h,map_zero]

theorem generic_divisors [IsIntegral X] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [IsProper f] [QuasiCompact (f ≫ₚ p)] : GenericDivisors f := by
  refine ⟨norm_at p f,?_⟩
  intro a z ha dim
  obtain ⟨u,rfl,hu⟩ := unit_lift ha
  have h := curve_image p f u z hu dim
  have ne : Order.height (f (genericPoint X)) ≠ ⊤ := by
    intro e
    exact height_fin (f ≫ₚ p) _ (by rw [← dim,e,top_add])
  have lt : Order.height (f (genericPoint X)) < Order.height (genericPoint X) := by
    rw [← dim]
    exact (ENat.lt_add_one_iff ne).mpr le_rfl
  rw [directImage_of_height_drop f z hu.1 (generic_step (f ≫ₚ p)) lt,if_pos dim] at h
  exact Finsupp.single_eq_zero.mp h

theorem principal_norm (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (f : X ⟶ Y) [IsProper f] [QuasiCompact (f ≫ₚ p)] : PrincipalNorm f := by
  apply principal_of_generic
  intro S _ i _
  have : QuasiCompact ((i ≫ₚ f) ≫ₚ p) := by rw [Category.assoc]; infer_instance
  exact (generic_divisors p (i ≫ₚ f)).generic ((i ≫ₚ f) ≫ₚ p)

variable (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]

/-- 通常の固有順像。始域の滑らかさも整性も不要。 -/
theorem criterion (f : X ⟶ Y) [IsProper f] [QuasiCompact (f ≫ₚ p)] : DivisorCriterion f := by
  rintro z ⟨x,u,hu,hs,ho⟩
  rw [← directImage_eq_pushCycle f (fun t h => (ResidueHeight.height_image p f t
    (Nat.ne_of_gt ((fieldDegree_pos_iff _).mpr h))).symm)]
  have h := principal_norm p f x hu.unit z ⟨hs,ho⟩
  split at h
  · obtain ⟨v,_,hv⟩ := h
    exact AddSubgroup.subset_closure (Or.inl ⟨f x,v.val,v.isUnit,hv⟩)
  · rw [h]
    exact zero_mem _

theorem projective_divisors [QuasiCompact p] : ProjectiveDivisors p := by
  intro n S _ i _
  have := projectiveMap_proper k n
  exact generic_divisors p _

theorem projection_norm [QuasiCompact p] : ProjectionNorm p :=
  (projective_divisors p).projection

theorem curve_degree (a : Source p) : CurveDegree a := (principal_norm p a.f).curve

theorem descend (a : Source p) : DivisorCriterion a.f :=
  proper_criterion a (norm_formula p a.f) (curve_degree p a)

def chern (cap : ∀ a : Source p, ℕ → AddMonoid.End (CH a.Y 8)) : ChernData p :=
  fromCycles (fun a => norm_formula p a.f) (curve_degree p) cap

#check @norm_formula
#check @principal_norm
#check @criterion
#check @projection_norm
#check @curve_degree
#check @descend
#check @chern
#print axioms norm_formula
#print axioms principal_norm
#print axioms criterion
#print axioms projection_norm
#print axioms curve_degree
#print axioms descend
#print axioms chern
end H4.Work.T03
end
