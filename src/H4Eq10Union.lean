import H4Eq10Reduced
import H4Eq10Parts

/-! # 互いに素な閉部分と滑らかな各成分への制限 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Bertini H4.Stacks433.EulerGeometry H4.Stacks433.Homogeneous
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y Z : Scheme.{0}} {p : X ⟶ Spec (.of k)} {L : Line X}
    {d : Fin 8 → k} {a : Axis → Values X} {i : Y ⟶ X}
open EulerGeometry.Spread Transverse
variable {c : Fin 3 → k}
open LocalCut Hironaka H4.Work.T17 H4.LM.BaseChange
open scoped Classical
open H4.Work.T06
variable {ι : Type} {P : Scheme.{0}} {q : P ⟶ Spec (.of k)}

theorem maximal_near {A B : Set X} {x : X} (ha : x ∈ A) (hb : IsClosed B)
    (dis : Disjoint A B) : maximalIn (A ∪ B) x ↔ maximalIn A x := by
  refine ⟨fun h => ⟨ha,fun y hy => h.2 y (Or.inl hy)⟩,fun h => ⟨Or.inl ha,?_⟩⟩
  rintro y (hy|hy) e
  · exact h.2 y hy e
  exact (Set.disjoint_left.mp dis ha (e.mem_closed hb hy)).elim

variable [AlgebraicGeometry.IsNoetherian X]

theorem reduced_union {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (dis : Disjoint A B) :
    reduced (A ∪ B) = reduced A + reduced B := by
  rw [reduced,reduced,reduced,← map_add]
  congr 1
  ext x
  rw [Finsupp.add_apply,components_value (ha.union hb),components_value ha,components_value hb]
  by_cases h : x ∈ A
  · rw [maximal_near h hb dis,if_neg (fun g : maximalIn B x => Set.disjoint_left.mp dis h g.1),
      add_zero]
  rw [if_neg (fun g : maximalIn A x => h g.1),zero_add]
  by_cases g : x ∈ B
  · rw [Set.union_comm,maximal_near g ha dis.symm]
  rw [if_neg (fun e : maximalIn B x => g e.1),if_neg (fun e : maximalIn (A ∪ B) x =>
    e.1.elim h g)]

theorem reduced_sum {A : Set X} (ha : IsClosed A) :
    reduced A = ∑ z ∈ (components A).support, prime 8 z := by
  rw [reduced]
  conv => lhs; rw [← Finsupp.sum_single (components A)]
  rw [Finsupp.sum,map_sum]
  exact Finset.sum_congr rfl fun z hz => by
    rw [cl_single,components_value ha,if_pos ((support_iff ha z).mp hz),one_zsmul]

theorem reduced_inter [IsClosedImmersion i] (p : X ⟶ Spec (.of k)) [Smooth (i ≫ₘ p)]
    {D : Set X} (hd : IsClosed D) :
    reduced (Set.range i ∩ D) =
      ∑ z ∈ (components (Set.range i)).support, reduced (closure {z} ∩ D) := by
  let G := (components (Set.range i)).support
  have hc := i.isClosedMap.isClosed_range
  unfold reduced
  rw [← map_sum]
  congr 1
  ext x
  rw [Finsupp.finsetSum_apply]
  have sub (z : X) (hz : z ∈ G) : closure {z} ⊆ Set.range i :=
    closure_minimal (Set.singleton_subset_iff.mpr ((support_iff hc z).mp hz).1) hc
  by_cases hx : x ∈ Set.range i
  · obtain ⟨z,⟨hz,hm⟩,uniq⟩ := branch p hx
    have hg : z ∈ G := (support_iff hc z).mpr hz
    rw [Finset.sum_eq_single_of_mem z hg]
    · have e : maximalIn (Set.range i ∩ D) x ↔ maximalIn (closure {z} ∩ D) x := by
        refine ⟨fun h => ⟨⟨hm,h.1.2⟩,fun w hw => h.2 w ⟨sub z hg hw.1,hw.2⟩⟩,?_⟩
        intro h
        refine ⟨⟨hx,h.1.2⟩,fun y hy e => h.2 y ⟨?_,hy.2⟩ e⟩
        obtain ⟨b,hb,_⟩ := branch p hy.1
        rw [← uniq b ⟨hb.1,e.mem_closed isClosed_closure hb.2⟩]
        exact hb.2
      rw [components_value (hc.inter hd),components_value (isClosed_closure.inter hd),e]
    intro b hb ne
    rw [components_value (isClosed_closure.inter hd),if_neg]
    exact fun h => ne (uniq b ⟨(support_iff hc b).mp hb,h.1.1⟩)
  rw [components_value (hc.inter hd),if_neg (fun h : maximalIn (Set.range i ∩ D) x => hx h.1.1)]
  symm
  apply Finset.sum_eq_zero
  intro z hz
  rw [components_value (isClosed_closure.inter hd),if_neg]
  exact fun h => hx (sub _ hz h.1.1)

#print axioms reduced_inter
#print axioms reduced_sum
end H4.Stacks433.Eq10
end
