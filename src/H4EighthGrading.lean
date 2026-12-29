import H4Work05Lower

/-! # 射影閉包の Segre 作用とその逆級数は指定された余次元を保つ -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.LM
open Compactification (closure projective affine)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {i : I} {a : Level i.val} {z : StageOver a} {hi : i.val < 6}
    (g : Geometry (i:=i) z hi)

theorem Geometry.segre_degree (div : Divisors g.H) (k n : ℕ) {x : CH z.Y 0}
    (hx : x ∈ degree z.Y 0 n) : g.data.S k x ∈ degree z.Y 0 (n+k) := by
  obtain ⟨c,hc,rfl⟩ := hx
  refine of_primes ((degree z.Y 0 (n+k)).comap (g.data.S k)) c ?_
  intro y hy
  let partAt (j : ℕ) := AddSubgroup.closure {v : CH (closure z) 0 |
    ∃ t : closure z, (Order.height t).toNat + j = (Order.height y).toNat + 6 ∧ v = prime 0 t}
  have cut (j : ℕ) : (g.H ^ j) (vertical z hi y) ∈ partAt j := by
    induction j with
    | zero =>
      rw [pow_zero,AddMonoid.End.one_apply]
      exact AddSubgroup.subset_closure ⟨Compactification.whole z hi y,by rw [add_zero,Compactification.whole_dim z hi y],rfl⟩
    | succ j ih =>
      have step : partAt j ≤ (partAt (j+1)).comap g.H := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨t,ht,rfl⟩
        refine (AddSubgroup.closure_le (partAt (j+1))).mpr ?_ (div t)
        rintro _ ⟨w,_,hw,rfl⟩
        exact AddSubgroup.subset_closure ⟨w,by omega,rfl⟩
      rw [pow_succ']
      exact step ih
  have push : partAt (6+k) ≤ (degree z.Y 0 (n+k)).comap (down z g.norm) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨t,ht,rfl⟩
    change down z g.norm (prime 0 t) ∈ degree z.Y 0 (n+k)
    have ep : down z g.norm (prime 0 t) =
        (residueDegree (projective z) t : ℤ) • prime 0 (projective z t) :=
      properPush_single _ _ _ _
    rw [ep]
    by_cases hd : residueDegree (projective z) t = 0
    · rw [hd,Nat.cast_zero,zero_zsmul]; exact AddSubgroup.zero_mem _
    have e := ResidueHeight.height_image (Compactification.field i z) (projective z) t hd
    have h := (codim_iff (Compactification.field i z) y n).mpr (hc y hy)
    apply AddSubgroup.zsmul_mem
    refine ⟨_,single_hom ((codim_iff (Compactification.field i z) _ (n+k)).mp ?_),rfl⟩
    rw [pointCodim] at h ⊢
    rw [e]
    omega
  change down z g.norm ((g.H ^ (6+k)) (liftWhole z hi g.lift (prime 0 y))) ∈ degree z.Y 0 (n+k)
  rw [liftWhole,descend_prime]
  exact push (cut _)

theorem Geometry.chern_degree (div : Divisors g.H) (k n : ℕ) {x : CH z.Y 0}
    (hx : x ∈ degree z.Y 0 n) : Moments.chern g.data.S k x ∈ degree z.Y 0 (n+k) := by
  induction k using Nat.strong_induction_on generalizing n x with
  | h k ih =>
    by_cases eq : k = 0
    · subst k; rw [Moments.chern,Todd.virtual_zero]; exact hx
    have e := Moments.inverse g.data.S k x
    have unit : Moments.segre g.data.S 0 x = x := by
      rw [Moments.segre,Todd.totalSix,PowerSeries.coeff_mk,if_pos rfl]; rfl
    rw [if_neg eq,Finset.sum_range_succ,Nat.sub_self,unit] at e
    rw [eq_neg_of_add_eq_zero_right e]
    apply AddSubgroup.neg_mem
    apply AddSubgroup.sum_mem
    intro j hj
    have h := Finset.mem_range.mp hj
    have mem : Moments.segre g.data.S (k-j) x ∈ degree z.Y 0 (n+(k-j)) := by
      rw [Moments.segre,Todd.totalSix,PowerSeries.coeff_mk,if_neg (by omega)]
      split
      · exact g.segre_degree div _ _ hx
      · exact AddSubgroup.zero_mem _
    have r := ih j h _ mem
    rwa [show n+(k-j)+j = n+k by omega] at r

#print axioms Geometry.segre_degree
#print axioms Geometry.chern_degree
end H4.Work.T05.OnFiber.Projective
end
