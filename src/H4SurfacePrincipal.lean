import H4SurfaceSum

/-! # 場所ごとの交叉の交換を有限台サイクルに適用する -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology IsLocalRing
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM.LogModel
namespace H4.Work.T04.Surface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open scoped Classical
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {y : X}

def coefficient (b : LocalRing y) (x : X) : ℤ :=
  if h : y ⋖ x then (colength h.1.le b).toNat else 0

omit [IsIntegral X] [IsLocallyNoetherian X] in
theorem coefficient_unit {b : LocalRing y} (h : IsUnit b) (x : X) :
    coefficient b x = 0 := by
  simp [coefficient,colength,Ideal.span_singleton_eq_top.mpr h]

theorem weighted_principal (hy : Order.coheight y = 2) {g : (LocalRing (genericPoint X))ˣ}
    {z : H4.Generic.Cycles.Cycle X} (hz : DivOf (genericPoint X) g z)
    {b : LocalRing y} (hb : b ≠ 0) (avoid : Avoids g b)
    {n : ∀ x : X, x ⤳ y → ℤ} (hn : Reads g b n) :
    weighted b n = ∑ x ∈ z.support, z x * coefficient b x := by
  by_cases hu : IsUnit b
  · rw [weighted_points hy hb n (Finset.Subset.refl _)]
    have zero (x : X) : along b n x = 0 := by
      rw [along]
      split
      · rename_i e
        simp [colength,Ideal.span_singleton_eq_top.mpr (hu.map (germ e.1.1.le))]
      · rfl
    simp [zero,coefficient_unit hu]
  obtain ⟨a,c,e,ha,hc,eq⟩ := exchange_h4 hy hb hu avoid
  let S := points a ∪ points c ∪ z.support
  have sa : points a ⊆ S := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have sc : points c ⊆ S := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have sz : z.support ⊆ S := Finset.subset_union_right
  rw [eq n hn,weighted_points hy ha _ sa,weighted_points hy hc _ sc,← Finset.sum_sub_distrib,
    Finset.sum_subset sz (fun x _ h => by rw [Finsupp.notMem_support_iff.mp h,zero_mul])]
  apply Finset.sum_congr rfl
  intro x _
  unfold along
  by_cases h : y ⋖ x ∧ x ⋖ genericPoint X
  · rw [dif_pos h,dif_pos h,coefficient,dif_pos h.1,← sub_mul,
      ord_difference ha hc e h.2 h.1.1.le (hz.2 x h.2)]
  · rw [dif_neg h,dif_neg h,sub_self]
    by_cases h1 : y ⋖ x
    · have hx : z x = 0 := not_ne_iff.mp fun ne => h ⟨h1,hz.1 x ne⟩
      rw [hx,zero_mul]
    · rw [coefficient,dif_neg h1,mul_zero]

#print axioms weighted_principal
end H4.Work.T04.Surface
end
