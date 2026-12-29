import H4Work05Lower
import H4Work05FlagLifts

/-!
# 無限遠の旗の最後の点から相対次数 6 の正規化を得る

一般点上での最後の切断を持ち上げる。閉部分上に残る項は、全空間で
同じ次元だけを取ると全て順像で消える。大域的な線形旗は不要。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open Compactification (closure projective whole affine)
open H4.Work.T05.Infinity
variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)
  {D : Scheme.{0}} [IsIntegral D] (r : D ⟶ z.Y) [IsClosedImmersion r]

abbrev edge := Compactification.boundary z
abbrev p := Compactification.projection z
abbrev jD := pullback.snd r (p z)
abbrev atGeneric (y : H4.Generic.Cycles.fiber r (p z)) := edge z (jD z r (incl r (p z) y))

omit [IsClosedImmersion r] in
theorem atGeneric_over (y : H4.Generic.Cycles.fiber r (p z)) :
    projective z (atGeneric z r y) = r (genericPoint D) := by
  change p z (pullback.snd r (p z) (incl r (p z) y)) = _
  rw [← Scheme.Hom.comp_apply,← pullback.condition,Scheme.Hom.comp_apply,
    (mem_range_iff r (p z) _).mp (Set.mem_range_self y)]

theorem lift_last (v : CH (total r (p z)) 0) (y : H4.Generic.Cycles.fiber r (p z))
    (e : resCH r (p z) 0 v = prime 0 y) :
    ∃ c : H4.Generic.Cycles.Cycle (total r (p z)),
      intoClosure (edge z) (p z) r v - prime 0 (atGeneric z r y) =
        intoClosure (edge z) (p z) r (cl 0 c) ∧
      ∀ t, c t ≠ 0 → projective z (edge z (jD z r t)) < r (genericPoint D) := by
  have : AlgebraicGeometry.IsNoetherian (Compactification.infinity z) := Diagonal.noeth (edge z)
  have : AlgebraicGeometry.IsNoetherian (total r (p z)) := by
    have := LocallyOfFiniteType.isLocallyNoetherian (jD z r)
    have := QuasiCompact.compactSpace_of_compactSpace (jD z r)
    exact ⟨⟩
  obtain ⟨u,rfl⟩ := cl_surj 0 v
  have eq : cl 0 (restrict r (p z) u) =
      cl 0 (restrict r (p z) (Finsupp.single (incl r (p z) y) 1)) := by
    have es : restrict r (p z) (Finsupp.single (incl r (p z) y) 1) = Finsupp.single y (1:ℤ) :=
      onOpen_single (incl r (p z)) y 1
    rw [es]; exact e
  obtain ⟨c,hc,hsmall⟩ := lift_relation r (p z) 0 _ _ eq
  refine ⟨c,?_,fun t ht => ?_⟩
  · have f : intoClosure (edge z) (p z) r (prime 0 (incl r (p z) y)) =
        prime 0 (atGeneric z r y) := by
      change closedPush (edge z) 0 (closedPush (jD z r) 0 (prime 0 (incl r (p z) y))) = _
      rw [show closedPush (jD z r) 0 (prime 0 (incl r (p z) y)) =
        prime 0 (jD z r (incl r (p z) y)) from closedPush_single _ _ _ _]
      exact closedPush_single _ _ _ _
    rw [hc,map_add,← f]
    exact add_sub_cancel_left _ _
  · change p z (pullback.snd r (p z) t) < _
    rw [← Scheme.Hom.comp_apply,← pullback.condition,Scheme.Hom.comp_apply]
    exact (closed_lt_iff r).mpr (strict_generic (hsmall t ht))

variable [IsIntegral (closure z)]

theorem small_drops (c : H4.Generic.Cycles.Cycle (total r (p z)))
    (small : ∀ t, c t ≠ 0 → projective z (edge z (jD z r t)) < r (genericPoint D))
    (y : closure z) (he : Order.height (r (genericPoint D)) = Order.height y)
    (d : ℕ) (hd : Order.coheight y = d)
    (gr : intoClosure (edge z) (p z) r (cl 0 c) ∈ degree (closure z) 0 d) :
    intoClosure (edge z) (p z) r (cl 0 c) ∈ dropped z := by
  let s := projective z ≫ Compactification.field i z
  let gradeD := projectCH (uniform_of_dimension_formula (graded_of_finiteType s)) 0 d
  let f := intoClosure (edge z) (p z) r
  have fix : gradeD (f (cl 0 c)) = f (cl 0 c) := projectCH_fix _ gr
  change f (cl 0 c) ∈ dropped z
  rw [← fix]
  refine of_primes ((dropped z).comap (gradeD.comp f)) c ?_
  intro t ht
  let w := edge z (jD z r t)
  have e : f (prime 0 t) = prime 0 w := by
    change closedPush (edge z) 0 (closedPush (jD z r) 0 (prime 0 t)) = _
    rw [show closedPush (jD z r) 0 (prime 0 t) = prime 0 (jD z r t) from closedPush_single _ _ _ _]
    exact closedPush_single _ _ _ _
  change gradeD (f (prime 0 t)) ∈ dropped z
  rw [e]
  by_cases hw : Order.coheight w = d
  · have hg : prime 0 w ∈ degree (closure z) 0 d := ⟨_,single_hom hw,rfl⟩
    rw [show gradeD (prime 0 w) = prime 0 w from projectCH_fix _ hg]
    refine AddSubgroup.subset_closure ⟨w,?_,rfl⟩
    intro ee
    have hh : Order.height w = Order.height y := by
      apply WithTop.add_right_cancel (ENat.natCast_ne_top d)
      exact (show Order.height w + d = Order.height (genericPoint (closure z)) by
        rw [← hw,height_add s]).trans (by rw [← hd,height_add s])
    have lt : Order.height (projective z w) + 1 ≤ Order.height (r (genericPoint D)) :=
      Order.height_add_one_le (small t ht)
    rw [ee,hh,he,ResidueHeight.tr_point s y] at lt
    exact (not_lt_of_ge lt) ((ENat.lt_add_one_iff (ENat.natCast_ne_top _)).mpr le_rfl)
  · have h0 : part d (Finsupp.single w (1:ℤ)) = 0 := by
      ext a
      by_cases ha : a = w
      · subst a; simp [part_apply,hw]
      · simp [part_apply,Finsupp.single_eq_of_ne ha]
    change cl 0 (part d (Finsupp.single w 1)) ∈ dropped z
    rw [h0,map_zero]; exact AddSubgroup.zero_mem _

theorem sixth_from_flag (hi : i.val < 6) (kill : Kills (vertical z hi))
    (H : AddMonoid.End (CH (closure z) 0)) (div : Divisors H)
    (s : Slices (edge z) (p z) (liftWhole z hi kill) H r)
    (unit : residueDegree (projective z) (atGeneric z r (s.y 5)) = 1) :
    Cuts z H (r (genericPoint D)) (whole z hi (r (genericPoint D))) 6 := by
  intro j _ hj
  split
  · rename_i h; subst j
    let y := atGeneric z r (s.y 5)
    have ey : projective z y = r (genericPoint D) := atGeneric_over z r _
    refine ⟨y,ey,unit,?_⟩
    obtain ⟨g,e⟩ := s.power 5 (by decide)
    obtain ⟨c,hc,hsmall⟩ := lift_last z r _ (s.y 5) g
    have el : liftWhole z hi kill (prime 0 (r (genericPoint D))) =
        vertical z hi (r (genericPoint D)) := by
      unfold liftWhole
      exact descend_prime _ _ _ _
    have e' := e.trans (congrArg (fun v => (H ^ (5+1)) v) el)
    rw [e'] at hc
    change (H ^ (5+1)) (vertical z hi (r (genericPoint D))) - prime 0 y =
      intoClosure (edge z) (p z) r (cl 0 c) at hc
    have hy := ResidueHeight.height_image (Compactification.field i z) (projective z) y
      (by rw [show residueDegree (projective z) y = 1 from unit]; decide)
    rw [ey] at hy
    obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height (closure z) y)
    have span : above z (r (genericPoint D)) 0 ≤ degree (closure z) 0 d := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨t,_,ht,rfl⟩
      have h := (codim_iff (projective z ≫ Compactification.field i z) y d).mpr hd.symm
      rw [add_zero,hy] at ht
      rw [pointCodim,ht] at h
      exact ⟨_,single_hom ((codim_iff (projective z ≫ Compactification.field i z) t d).mp h),rfl⟩
    change (H ^ (5+1)) (vertical z hi (r (genericPoint D))) - prime 0 y ∈ dropped z
    rw [hc]
    apply small_drops z r c hsmall y hy d hd.symm
    rw [← hc]
    exact (degree _ _ d).sub_mem (span (whole_power z hi div _ 6 le_rfl))
      ⟨_,single_hom hd.symm,rfl⟩
  · rename_i h; exact whole_lower z hi div _ j (by omega)

#print axioms sixth_from_flag
end H4.Work.T05.OnFiber.Projective
end
