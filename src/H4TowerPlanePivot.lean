import H4TowerPlaneDouble

/-! # 偏極式から一つの平方とパラメータ列を取り出す
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.LM H4.Work.T06
open H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Plane
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000
variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}}
open Finset IsLocalRing H4.LM.Bertini H4.Work.T04.Surface
open scoped Classical
section
variable {R ι : Type} [CommRing R] [Fintype ι]
    (x r : ι → R) (d t : R)
    (sq : (∑ j, x j * r j) + d * t^2 = 0)
    (i : ι) (hx : IsUnit (x i)) (hd : IsUnit d)

include sq in
theorem in_pivot (I : Ideal R) (mem : ∀ j, j ≠ i → r j ∈ I) :
    x i * r i + d * t^2 ∈ I := by
  rw [← add_sum_erase _ _ (mem_univ i)] at sq
  have e : x i * r i + d * t^2 = - ∑ j ∈ univ.erase i, x j * r j := by
    rw [eq_neg_iff_add_eq_zero,add_right_comm,sq]
  rw [e]
  exact I.neg_mem (I.sum_mem fun j hj => I.mul_mem_left _ (mem j (mem_erase.mp hj).1))

include sq hx hd in
theorem pivot_power (I : Ideal R) (mem : ∀ j, j ≠ i → r j ∈ I) :
    I ⊔ Ideal.span {r i} = I ⊔ Ideal.span {t^2} := by
  have e := in_pivot x r d t sq i I mem
  refine le_antisymm (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_))
    (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_))
  · let J := I ⊔ Ideal.span {t^2}
    have b : t^2 ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    apply (J.unit_mul_mem_iff_mem hx).mp
    exact (J.add_mem_iff_left (J.mul_mem_left d b)).mp (Ideal.mem_sup_left e)
  · let J := I ⊔ Ideal.span {r i}
    have b : r i ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    apply (J.unit_mul_mem_iff_mem hd).mp
    exact (J.add_mem_iff_right (J.mul_mem_left _ b)).mp (Ideal.mem_sup_left e)

include sq hx in
theorem pivot_span :
    Ideal.span (Set.range (fun j => if j = i then t else r j)) =
    Ideal.span (insert t (Set.range r)) := by
  let J := Ideal.span (Set.range (fun j => if j = i then t else r j))
  have mem (j) (ne : j ≠ i) : r j ∈ J := Ideal.subset_span ⟨j,if_neg ne⟩
  have b : t ∈ J := Ideal.subset_span ⟨i,if_pos rfl⟩
  refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr (Set.insert_subset b ?_))
  · rintro _ ⟨j,rfl⟩
    dsimp only
    split
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨j,rfl⟩
  rintro _ ⟨j,rfl⟩
  by_cases e : j = i
  · subst j
    apply (J.unit_mul_mem_iff_mem hx).mp
    exact (J.add_mem_iff_left (J.mul_mem_left d (Ideal.pow_mem_of_mem J b 2 (by decide)))).mp
      (in_pivot x r d t sq i J mem)
  exact mem j e
end

#print axioms pivot_power
#print axioms pivot_span
end H4.Stacks433.Plane
end
