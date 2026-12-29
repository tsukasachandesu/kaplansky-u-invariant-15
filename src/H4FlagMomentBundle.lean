import H4FlagMomentExpansion

/-! # 二つの超平面と試験束の商直線の交点
基底の指定有理点でのみ射影束の枠を選ぶ。大域的な直積分解は使わない。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.LM (projectiveSpace projectiveMap)
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Flag
open H4.Work.T04 H4.Work.T04.Hyperplane H4.Work.FlagProbe.Plane
namespace H4.Work.T09.Direct
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000

variable (k : Type) [Field k] [Infinite k] (a b : ℕ)

def baseCut (s t : ℕ) : CH (prod k a b) 0 :=
  (leftH k a b ^ s) ((rightH k a b ^ t) (prime 0 (genericPoint (prod k a b))))

theorem base_excess (s t : ℕ) (h : a < s ∨ b < t) : baseCut k a b s t = 0 := by
  unfold baseCut
  rcases h with hs|ht
  · exact pulled_excess k (prod_qp k a b) (leftP k a b) s hs _
  · rw [rightH,pulled_excess k (prod_qp k a b) (rightP k a b) t ht,map_zero]

theorem base_point :
    ∃ s : Spec (.of k) ⟶ prod k a b, s ≫ₘ baseP k a b = 𝟙 _ ∧
      ∀ t, baseCut k a b a b = prime 0 (s t) := by
  obtain ⟨i,_,hi,eq⟩ := product_cut k a b a
  obtain ⟨s,hs,he⟩ := rational k a
  refine ⟨s ≫ₘ i,?_,fun t => ?_⟩
  · rw [baseP,Category.assoc,← Category.assoc i,hi,Category.id_comp,hs]
  · unfold baseCut
    rw [eq,power k a a le_rfl,Scheme.Hom.comp_apply,he]
    exact closedPush_single ..

variable {k a b} {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    {q : X ⟶ Spec (.of k)} [LocallyOfFiniteType q] (hq : H4.LM.QuasiProjective q)
    (π : X ⟶ prod k a b) [Flat π] [LocallyOfFinitePresentation π] [GeometricallyIntegral π]
    (L : Frames X)

/-- ξ^r π^*(h₁^s h₂^t)。基底の二作用と商直線の作用を実際の整数 Chow 群で取る。 -/
def cut (s t r : ℕ) : CH X 0 :=
  (first L 0 hq ^ r) (flatCH π 0 (baseCut k a b s t))

theorem cut_excess (s t r : ℕ) (h : a < s ∨ b < t) : cut hq π L s t r = 0 := by
  rw [cut,base_excess k a b s t h,map_zero,map_zero]

/-- 点上の P⁶ と商直線の同定。必要なのは指定した有理点一つの上だけ。 -/
def FiberAt (s : Spec (.of k) ⟶ prod k a b) : Prop :=
  ∃ j : projectiveSpace k 6 ⟶ X, IsPullback j (projectiveMap k 6) π s ∧
    first (L.pull j) 0 (qp k 6) = act k (bundle (𝟙 (projectiveSpace k 6)))

theorem cut_top (hbase : π ≫ₘ baseP k a b = q)
    (fiber : ∀ s, s ≫ₘ baseP k a b = 𝟙 _ → FiberAt π L s) :
    ∃ x : X, cut hq π L a b 6 = prime 0 x ∧ residueDegree q x = 1 := by
  obtain ⟨s,hs,h⟩ := base_point k a b
  obtain ⟨j,sq,line⟩ := fiber s hs
  have : IsClosedImmersion s := by
    have : IsClosedImmersion (s ≫ₘ baseP k a b) := by rw [hs]; infer_instance
    exact IsClosedImmersion.of_comp _ (baseP k a b)
  have : IsClosedImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  let t := genericPoint (Spec (.of k))
  let z := liftPoint π (s t)
  have eq : z = j (genericPoint (projectiveSpace k 6)) := by
    have le : j (genericPoint (projectiveSpace k 6)) ≤ z := by
      apply (le_lift π _ _).mpr
      rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply,
        Subsingleton.elim (projectiveMap k 6 _) t]
    have mem : z ∈ Set.range (pullback.fst π s) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨t,(projection π (s t)).symm⟩
    obtain ⟨w,hw⟩ := mem
    have ew : j (sq.isoPullback.inv w) = z := by
      rw [← Scheme.Hom.comp_apply,sq.isoPullback_inv_fst,hw]
    have ge : z ≤ j (genericPoint (projectiveSpace k 6)) := ew ▸
      (genericPoint_specializes (sq.isoPullback.inv w)).map j.continuous
    exact (Specializes.antisymm le ge).eq
  obtain ⟨x,ht,hd⟩ := H4.Work.FlagProbe.Plane.top k 6
  refine ⟨j x,?_,?_⟩
  · rw [cut,h t,flat_prime]
    change (first L 0 hq ^ 6) (prime 0 z) = _
    rw [eq]
    rw [← show closedPush j 0 (prime 0 (eta k 6)) = prime 0 (j (genericPoint _)) from
      closedPush_single _ _ _ _,through_closed k hq (qp k 6) j L,line,ht]
    exact closedPush_single ..
  · have w := residueDegree_comp j q x
    rw [residueDegree_one j,mul_one,← hbase,← Category.assoc,sq.w,Category.assoc,hs,
        Category.comp_id,hd] at w
    rw [hbase] at w
    exact w.symm


/-- 短い列に対する積は順像前に消える。 -/
theorem short_class (i j : Fin 20)
    (ha : a+b = (index i).1 - (index i).2.1)
    (hm : (index j).1 = (index i).1) (hl : (index j).2.1 < (index i).2.1) :
    expand (cut hq π L) (factors j) 0 0 (6-(index i).2.1) = 0 := by
  apply excess_terms _ (cut_excess hq π L)
  have hj := sizes j
  have hi := sizes i
  omega

theorem top_class (i j : Fin 20) (r : Fin 3)
    (ha : a+b = (index i).1 - (index i).2.1)
    (hb : b = r.val) (hr : r ≤ (index i).2.2)
    (hm : (index j).1 = (index i).1) (hl : (index j).2.1 = (index i).2.1) :
    expand (cut hq π L) (factors j) 0 0 (6-(index i).2.1) =
      (scale (factors j) * lead r (index j).2.2) • cut hq π L a b 6 := by
  have hi := sizes i
  have hj := sizes j
  have low : ∀ u : Fin 20, 2 * (index u).2.2.val ≤ (factors u).sum := by decide
  have hh := low i
  rw [terminal_terms _ (cut_excess hq π L) _ _ _ _ (by omega),
      show 6-(index i).2.1+(factors j).length = 6 by omega]
  have e : coeffAt b (factors j) 0 = scale (factors j) * lead r (index j).2.2 := by
    rw [hb,leading j r (by omega)]
  rw [e]

#print axioms cut_top
#print axioms short_class
#print axioms top_class
end H4.Work.T09.Direct
end
