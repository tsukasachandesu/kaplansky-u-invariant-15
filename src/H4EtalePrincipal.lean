import H4EtaleComponents
import H4EtaleOrder
import H4LowDegrees

/-! # 有限エタール引き戻しは主因子を各成分の主因子の和に写す -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.BaseChange
namespace H4.Etale
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000
variable {X W : Scheme.{0}} (p : W ⟶ X) [Flat p]
    [AlgebraicGeometry.IsNoetherian W] {s t : W}

omit [Flat p] in
theorem branch_divisor [∀ x, T1Space (p.fiber x)]
    (x : X) (u : LocalRing x) (hu : IsUnit u) (s : W) (e : p s = x) :
    ∃ d : H4.Generic.Cycles.Cycle W, Principal d ∧ (∀ t, d t ≠ 0 → t ⋖ s) ∧
      ∀ t : W, ∀ h : p t ⋖ x, ∀ a b : LocalRing (p t),
        IsUnit (germ h.1.le a) → IsUnit (germ h.1.le b) →
        germ h.1.le a - u * germ h.1.le b ∈ maximalIdeal (LocalRing x) →
        d t = term t (closedStalk p t a) s - term t (closedStalk p t b) s := by
  subst x
  obtain ⟨d,supp,ord⟩ := finiteDivisors_of_noetherian W s _ (hu.map (closedStalk p s))
  refine ⟨d,⟨s,_,hu.map (closedStalk p s),supp,ord⟩,supp,?_⟩
  intro t h a b ha hb he
  by_cases sp : s ⤳ t
  · have cov := above_cover p h sp rfl
    have nat (a) : closedStalk p s (germ h.1.le a) = germ sp (closedStalk p t a) :=
      p.stalkSpecializes_stalkMap_apply s t sp a
    have ua : IsUnit (germ sp (closedStalk p t a)) := (nat a) ▸ ha.map (closedStalk p s)
    have ub : IsUnit (germ sp (closedStalk p t b)) := (nat b) ▸ hb.map (closedStalk p s)
    rw [term,dif_pos sp,term,dif_pos sp]
    apply order_unique sp (ord t cov)
    refine ⟨_,_,_,_,ua,ub,?_,(ENat.natCast_toNat (colength_finite cov ua)).symm,
      (ENat.natCast_toNat (colength_finite cov ub)).symm,rfl⟩
    rw [← nat,← nat,← map_mul,← map_sub]
    change ¬ IsUnit (closedStalk p s _)
    rw [isUnit_map_iff]
    exact he
  · have zero : d t = 0 := not_ne_iff.mp fun n => sp (supp _ n).1.le
    rw [term,dif_neg sp,term,dif_neg sp,zero,sub_zero]

variable {k : Type} [Field k] (π : W ⟶ Spec (.of k)) [LocallyOfFiniteType π] [IsIntegral W]

omit [AlgebraicGeometry.IsNoetherian W] in
include π in
theorem project_cover [LocallyQuasiFinite p] (h : t ⋖ s) : p t ⋖ p s := by
  have le := Order.coheight_le_krullDim s
  rw [(H4.LM.krullDim_trdeg π).1] at le
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp
    (ne_of_lt ((WithBot.coe_le_coe.mp le).trans_lt (by simp)))
  have hs := hd.symm
  have ht := Low.graded_of_finiteType π _ _ h
  rw [H4.Orthogonal.BigCell.coheight_flat_quasiFinite p t,
    H4.Orthogonal.BigCell.coheight_flat_quasiFinite p s] at ht
  rw [H4.Orthogonal.BigCell.coheight_flat_quasiFinite p s] at hs
  refine ⟨⟨h.1.le.map p.continuous,fun e => h.1.ne
    (single_specialization p h.1.le (Specializes.antisymm (h.1.le.map p.continuous) e).eq).symm⟩,?_⟩
  intro y l r
  have bad := (add_le_add_left (Order.coheight_add_one_le r) 1).trans (Order.coheight_add_one_le l)
  rw [ht,hs] at bad
  norm_cast at bad
  omega

variable [IsLocallyNoetherian X] [GeometricallyReduced p]

omit [IsIntegral W] [LocallyOfFiniteType π] in
theorem pull_sum_of_cover [∀ x, T1Space (p.fiber x)] (cover : ∀ ⦃t s : W⦄, t ⋖ s → p t ⋖ p s)
    (z : H4.Generic.Cycles.Cycle X) (hz : Principal z) :
    ∃ (A : Finset W) (d : W → H4.Generic.Cycles.Cycle W),
      (∀ s ∈ A, Principal (d s)) ∧ pullCycle p z = ∑ s ∈ A, d s := by
  obtain ⟨x,u,hu,supp,ord⟩ := hz
  choose! d hd using branch_divisor p x u hu
  refine ⟨lifts p x,d,fun s hs => (hd s ((mem_lifts p _).mp hs)).1,?_⟩
  ext t
  rw [pull_at,Finsupp.finsetSum_apply]
  by_cases h : p t ⋖ x
  · obtain ⟨a,b,m,n,ha,hb,eq,ea,eb,e⟩ := ord _ h
    have va := colength_sum p h a ha
    have vb := colength_sum p h b hb
    rw [ea,ENat.toNat_natCast] at va
    rw [eb,ENat.toNat_natCast] at vb
    rw [e,va,vb,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s hs =>
      ((hd s ((mem_lifts p _).mp hs)).2.2 t h a b ha hb eq).symm
  · rw [not_ne_iff.mp (fun ne => h (supp (p t) ne))]
    symm
    refine Finset.sum_eq_zero fun s hs => not_ne_iff.mp fun ne => h ?_
    have e := (mem_lifts p _).mp hs
    rw [← e]
    exact cover ((hd s e).2.1 _ ne)

variable [LocallyQuasiFinite p]

include π in
theorem pull_sum (z : H4.Generic.Cycles.Cycle X) (hz : Principal z) :
    ∃ (A : Finset W) (d : W → H4.Generic.Cycles.Cycle W),
      (∀ s ∈ A, Principal (d s)) ∧ pullCycle p z = ∑ s ∈ A, d s :=
  pull_sum_of_cover p (fun _ _ => project_cover p π) z hz

include π in
theorem pull_principal (m : ℤ) (z : H4.Generic.Cycles.Cycle X) (hz : Principal z) :
    pullCycle p z ∈ relations W m := by
  obtain ⟨A,d,hd,e⟩ := pull_sum p π z hz
  rw [e]
  exact AddSubgroup.sum_mem _ (fun s hs => AddSubgroup.subset_closure (Or.inl (hd s hs)))

#print axioms pull_sum
#print axioms pull_principal
end H4.Etale
end
