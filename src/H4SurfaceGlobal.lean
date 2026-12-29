import H4SurfaceSection
import H4LowPrimes

/-!
# 主因子の交叉を各成分上の主因子の和として表す

整な台上での整数サイクルの等式。切断を変える必要はなく、
同じ切断と同じ有理関数を全余次元二の点にわたって使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel H4.LM.Bertini
namespace H4.Work.T04.Surface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open scoped Classical
variable {X : Scheme.{0}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] {x y : X}
    {l : Line X} {s : Values X} {g : (LocalRing (genericPoint X))ˣ}
    {z : H4.Generic.Cycles.Cycle X}

theorem restrict_at (g : (LocalRing (genericPoint X))ˣ)
    (hs : l.IsSection s) (hu : IsUnit (s (genericPoint X)))
    (hy : Order.coheight y = 2) (ne : s y ≠ 0) :
    weighted (s y) (fun x _ => restrictDiv g x y) =
      ∑ x ∈ (slice hs (genericPoint X)).support, slice hs (genericPoint X) x * restrictDiv g x y := by
  let D := slice hs (genericPoint X)
  let S := points (s y) ∪ D.support
  have le : D.support ⊆ S := Finset.subset_union_right
  rw [weighted_points hy ne _ (show points (s y) ⊆ S from Finset.subset_union_left)]
  change _ = ∑ x ∈ D.support, D x * restrictDiv g x y
  rw [Finset.sum_subset le (fun x _ h => by rw [Finsupp.notMem_support_iff.mp h,zero_mul])]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold along
  split
  · rename_i e
    rw [← weight_at hs hu e.2 e.1.1.le]
  · rename_i h
    by_cases u : D x = 0
    · rw [u,zero_mul]
    · have v : restrictDiv g x y = 0 :=
        not_ne_iff.mp fun a => h ⟨(component g x).choose_spec.2.1 y a,slice_supp hs u⟩
      rw [v,mul_zero]

omit [AlgebraicGeometry.IsNoetherian X] in
theorem away_support (hz : DivOf (genericPoint X) g z) (avoid : ∀ y, Avoids g (s y))
    (x : X) (hx : z x ≠ 0) : IsUnit (s x) := by
  by_contra h
  have cov := hz.1 _ hx
  have mem : s x ∈ vanishing (specializes_refl x) := by
    rw [(point_max (specializes_refl x)).mpr rfl]; exact h
  obtain ⟨w,hw⟩ := avoid x x (specializes_refl x) cov mem
  apply hx
  have zer := order_zero_of_unit cov.1.le w.val w.isUnit
  change HasOrder _ (atGeneric x w.val) 0 at zer
  rw [hw] at zer
  exact order_unique _ (hz.2 x cov) zer

theorem interchange (gr : Low.Graded X) (hz : DivOf (genericPoint X) g z)
    (hs : l.IsSection s) (hu : IsUnit (s (genericPoint X)))
    (ne : ∀ y, s y ≠ 0) (avoid : ∀ y, Avoids g (s y)) :
    (∑ x ∈ z.support, z x • slice hs x) =
      ∑ x ∈ (slice hs (genericPoint X)).support, slice hs (genericPoint X) x • restrictDiv g x := by
  ext y
  simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  by_cases hy : Order.coheight y = 2
  · have e := (weighted_principal hy hz (ne y) (avoid y) (reads_restriction g y (s y))).symm.trans
      (restrict_at g hs hu hy (ne y))
    refine Eq.trans ?_ e
    apply Finset.sum_congr rfl
    intro x hx
    rw [slice_at hs (away_support hz avoid x (Finsupp.mem_support_iff.mp hx))]
  have bad {t : X} (hx : t ⋖ genericPoint X) (ht : y ⋖ t) : False := by
    apply hy
    rw [gr _ _ ht, gr _ _ hx,Curve.generic_height]
    decide
  rw [Finset.sum_eq_zero,Finset.sum_eq_zero]
  · intro x hx
    have h : restrictDiv g x y = 0 :=
      not_ne_iff.mp fun n => bad (slice_supp hs (Finsupp.mem_support_iff.mp hx))
        ((component g x).choose_spec.2.1 _ n)
    rw [h,mul_zero]
  · intro x hx
    have h : slice hs x y = 0 :=
      not_ne_iff.mp fun n => bad (hz.1 _ (Finsupp.mem_support_iff.mp hx)) (slice_supp hs n)
    rw [h,mul_zero]

theorem cut_principal (gr : Low.Graded X) (hz : DivOf (genericPoint X) g z)
    (hs : l.IsSection s) (hu : IsUnit (s (genericPoint X)))
    (ne : ∀ y, s y ≠ 0) (avoid : ∀ y, Avoids g (s y)) (m : ℤ) :
    (∑ x ∈ z.support, z x • cl m (slice hs x)) = 0 := by
  simp_rw [← map_zsmul]
  rw [← map_sum,interchange gr hz hs hu ne avoid,map_sum]
  apply Finset.sum_eq_zero
  intro x _
  rw [map_zsmul,cl_principal m (z:=restrictDiv g x) (component g x).choose_spec.1,smul_zero]

#print axioms interchange
#print axioms cut_principal
end H4.Work.T04.Surface
end
