import H4Work06ToddLine

/-!
# 二つの切断の交叉順序の交換

余次元一の成分を共有しない切断を選ぶ。余次元二の局所環での
OpenAI の整数交点数を使い、特異な素サイクルの上でも交換する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Line Cut Component Source Pieces QuasiProjective)
namespace H4.Work.T06
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open H4.LM.Bertini T04.Surface
open OAI.AlgebraicGeometry.Divisors.LineBundles
open SurfaceRationalOrderIntersection.BundleCycles SurfaceProperCriterion.BundleCycles
open SurfaceIntersectionFormula.BundleCycles
open scoped Classical
variable {k : Type} [Field k] [Infinite k] {X : Scheme.{0}} [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p]
    {a b : Line X} {s t : H4.LM.Bertini.Values X} {x y : X}

private theorem weight (hs : a.IsSection s) (us : IsUnit (s (genericPoint X)))
    (hy : Order.coheight y = 2) (f : LocalRing y) :
    surfaceIntersectionNumber f (s y) =
      ∑ x ∈ (slice hs (genericPoint X)).support, slice hs (genericPoint X) x * coefficient f x := by
  let z := slice hs (genericPoint X)
  have ne : s y ≠ 0 := by
    have u := T04.Moving.unit_germ hs (genericPoint_specializes y) us
    exact fun e => u.ne_zero (by rw [e,map_zero])
  have le : points (s y) ⊆ points (s y) ∪ z.support := Finset.subset_union_left
  rw [← weighted_section,weighted_points hy ne _ le]
  change _ = ∑ x ∈ z.support, z x * coefficient f x
  rw [Finset.sum_subset (show z.support ⊆ points (s y) ∪ z.support from
    Finset.subset_union_right) (fun x _ h => by rw [Finsupp.notMem_support_iff.mp h,zero_mul])]
  apply Finset.sum_congr rfl
  intro x _
  unfold along
  split
  · rename_i e
    rw [coefficient,dif_pos e.1,← weight_at hs us e.2 e.1.1.le]
  · rename_i h
    by_cases h1 : y ⋖ x
    · have zero : z x = 0 := not_ne_iff.mp fun e => h ⟨h1,slice_supp hs e⟩
      rw [zero,zero_mul]
    · rw [coefficient,dif_neg h1,mul_zero]

omit [IsIntegral X] in
theorem cap_slice (qp : QuasiProjective p) (m : ℤ)
    (hs : a.IsSection s) (u : IsUnit (s x)) :
    first a qp m (prime m x) = cl m (slice hs x) := by
  obtain ⟨w,hw⟩ := coordinates a hs
  have e (z : X) : w.eqn z = s z * ((a.frame z z)⁻¹).val := hw z z (a.mem z)
  have h : IsUnit (w.eqn x) := by rw [e]; exact u.mul (Units.isUnit _)
  have eq : (w.data _ h).cycle = (T04.Surface.data hs _ u).cycle :=
    CutData.change_equation _ _ fun z => Associated.symm ⟨_,(e z).symm⟩
  rw [first,T04.first_prime,← (frames a).firstPrime_eq m w h,slice,dif_pos u,← eq]
  rfl

private def meet (hs : a.IsSection s) (ht : b.IsSection t) :=
  ∑ x ∈ (slice hs (genericPoint X)).support, slice hs (genericPoint X) x • slice ht x

private theorem formula (qp : QuasiProjective p) (m : ℤ)
    (hs : a.IsSection s) (ht : b.IsSection t) (us : IsUnit (s (genericPoint X)))
    (good : ∀ x, x ⋖ genericPoint X → IsUnit (s x) ∨ IsUnit (t x)) :
    first b qp m (first a qp m (prime m (genericPoint X))) = cl m (meet hs ht) ∧
    ∀ y, meet hs ht y =
      ∑ x ∈ (slice hs (genericPoint X)).support, slice hs (genericPoint X) x * coefficient (t y) x := by
  let z := slice hs (genericPoint X)
  have ok (x : X) (hx : x ∈ z.support) : IsUnit (t x) := by
    have hz := Finsupp.mem_support_iff.mp hx
    refine (good x (slice_supp hs hz)).resolve_left ?_
    intro h
    apply hz
    unfold z
    rw [slice_at hs us,coefficient_unit h]
  constructor
  · rw [cap_slice qp m hs us]
    have e : z = ∑ x ∈ z.support, Finsupp.single x (z x) := (Finsupp.sum_single z).symm
    change first b qp m (cl m z) = _
    conv => lhs; rw [e,map_sum,map_sum]
    rw [meet,map_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [cl_single,map_zsmul,cap_slice qp m ht (ok x hx),map_zsmul]
  · intro y
    simp only [meet,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [slice_at ht (ok x hx)]

private theorem away (gr : Low.Graded X) (hs : a.IsSection s) (ht : b.IsSection t)
    (hy : Order.coheight y ≠ 2) : meet hs ht y = 0 := by
  simp only [meet,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have h : slice ht x y = 0 := by
    by_contra ne
    apply hy
    rw [gr _ _ (slice_supp ht ne),gr _ _ (slice_supp hs (Finsupp.mem_support_iff.mp hx)),
      Curve.generic_height]
    decide
  rw [h,mul_zero]

private theorem generated (qp : QuasiProjective p) (m : ℤ) (ga : Generated a) (gb : Generated b) :
    first b qp m (first a qp m (prime m (genericPoint X))) =
    first a qp m (first b qp m (prime m (genericPoint X))) := by
  obtain ⟨s,hs,u⟩ := T04.Moving.section_avoiding p ga (Set.finite_singleton (genericPoint X))
  have us := u _ (Set.mem_singleton _)
  obtain ⟨U,hU,h⟩ := (T04.Surface.data hs _ us).avoids
  obtain ⟨t,ht,v⟩ := T04.Moving.section_avoiding p gb
    ((finite_boundary _ U hU).insert (genericPoint X))
  have ut := v _ (Set.mem_insert _ _)
  have good (x) (hx : x ⋖ genericPoint X) : IsUnit (s x) ∨ IsUnit (t x) :=
    or_iff_not_imp_left.mpr fun hu => v _ (Set.mem_insert_of_mem _ ⟨hx,fun e => hu (h x e)⟩)
  obtain ⟨e,ev⟩ := formula qp m hs ht us good
  obtain ⟨f,fv⟩ := formula qp m ht hs ut (fun x hx => (good x hx).symm)
  rw [e,f]
  apply congrArg (cl m)
  ext y
  by_cases hy : Order.coheight y = 2
  · by_cases a0 : IsUnit (s y)
    · have zero (x : X) : slice hs (genericPoint X) x * coefficient (t y) x = 0 := by
        by_cases hx : y ⋖ x
        · have u : IsUnit (s x) := Ideal.span_singleton_eq_top.mp
            ((span_germ hs hx.1.le).symm.trans
              (Ideal.span_singleton_eq_top.mpr (a0.map (germ hx.1.le))))
          rw [slice_at hs us,coefficient_unit u,zero_mul]
        · rw [coefficient,dif_neg hx,mul_zero]
      simp only [ev,fv,zero,coefficient_unit a0,mul_zero,Finset.sum_const_zero]
    by_cases b0 : IsUnit (t y)
    · have zero (x : X) : slice ht (genericPoint X) x * coefficient (s y) x = 0 := by
        by_cases hx : y ⋖ x
        · have u : IsUnit (t x) := Ideal.span_singleton_eq_top.mp
            ((span_germ ht hx.1.le).symm.trans
              (Ideal.span_singleton_eq_top.mpr (b0.map (germ hx.1.le))))
          rw [slice_at ht ut,coefficient_unit u,zero_mul]
        · rw [coefficient,dif_neg hx,mul_zero]
      simp only [ev,fv,zero,coefficient_unit b0,mul_zero,Finset.sum_const_zero]
    have sn : s y ≠ 0 := fun e => (T04.Moving.unit_germ hs (genericPoint_specializes y) us).ne_zero
      (by rw [e,map_zero])
    have tn : t y ≠ 0 := fun e => (T04.Moving.unit_germ ht (genericPoint_specializes y) ut).ne_zero
      (by rw [e,map_zero])
    rw [ev,fv,← weight hs us hy,← weight ht ut hy]
    apply surfaceIntersectionNumber_comm _ _ tn sn (surface_dim hy)
    apply surfaceProperPair_radical _ _ sn (surface_dim hy) b0 a0
    intro P hp
    have := hp.isPrime
    obtain ⟨x,hx,rfl⟩ := of_prime P
    obtain ⟨mem,_,cov⟩ := (minimal_iff sn hy hx).mp hp
    exact fun hn => (good _ cov).elim (fun e => mem (T04.Moving.unit_germ hs hx e))
      (fun e => hn (T04.Moving.unit_germ ht hx e))
  · rw [away (Low.graded_of_finiteType p) hs ht hy,away (Low.graded_of_finiteType p) ht hs hy]

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem on_top (qp : QuasiProjective p) (m : ℤ) (a b : Line X) :
    first b qp m (first a qp m (prime m (genericPoint X))) =
    first a qp m (first b qp m (prime m (genericPoint X))) := by
  have q := qp
  obtain ⟨n,i,hi,_⟩ := q
  obtain ⟨u,au,gu⟩ := H4.LM.Bertini.Forms.generated_pair
    (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k) i a
  obtain ⟨v,bv,gv⟩ := H4.LM.Bertini.Forms.generated_pair
    (MvPolynomial.homogeneousSubmodule (Fin (n+1)) k) i b
  have e := generated qp m au bv
  have f := generated qp m gu bv
  have g := generated qp m au gv
  have h := generated qp m gu gv
  have add (r s : AddMonoid.End (CH X m)) (z : CH X m) : (r+s) z = r z + s z := rfl
  simp only [first_tensor,add,map_add] at e f g
  have z := congrArg₂ (· - ·) (congrArg₂ (· - ·) e f) (congrArg₂ (· - ·) g h)
  abel_nf at z
  exact z

omit [IsIntegral X] in
theorem first_commute (qp : QuasiProjective p) (m : ℤ) (a b : Line X) :
    Commute (first a qp m) (first b qp m) := by
  apply ext_prime
  intro x
  obtain ⟨T,i,hT,hi,rfl⟩ := H4.LM.existsIntegralClosure x
  have := Hironaka.isNoetherian_of_locallyOfFiniteType i
  have q : QuasiProjective (i ≫ p) := by
    obtain ⟨n,j,hj,e⟩ := qp
    exact ⟨n,i ≫ j,inferInstance,by rw [Category.assoc,e]⟩
  have h := congrArg (closedPush i m) (on_top q m (b.pull i) (a.pull i))
  rw [first_closed _ qp,first_closed _ qp,first_closed _ qp,first_closed _ qp,
    show closedPush i m (prime m (genericPoint T)) = prime m (i (genericPoint T)) from
      closedPush_single _ m _ 1] at h
  exact h

#print axioms first_commute
end H4.Work.T06
end
