import H4EulerLocalComponents

/-! # 閉集合上で一対一の射による被約サイクルの順像 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Bertini H4.Work.T04.Surface H4.Work.T06
namespace H4.Stacks433.EulerGeometry.LocalCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.Stacks433.Euler
open scoped Classical
open H4.Work.T17 H4.LM.BaseChange H4.Orthogonal.BigCell
variable {X Y : Scheme.{0}} (π : X ⟶ Y) {A : Set X} {B : Set Y}

theorem section_degree {y : Y} (a : Spec (Y.residueField y) ⟶ X)
    (e : a ≫ₘ π = Y.fromSpecResidueField y) (t : Spec (Y.residueField y)) :
    Cycles.residueDegree π (a t) = 1 := by
  have h := Cycles.residueDegree_comp a π t
  rw [e,Cycles.residueDegree_one] at h
  exact Nat.eq_one_of_mul_eq_one_right h.symm

variable [IsProper π] (ca : IsClosed A) (cb : IsClosed B)
    (bij : Set.BijOn π A B) (one : ∀ x ∈ A, Cycles.residueDegree π x = 1)

include ca bij in
theorem reflects_specialization {x z : X} (hx : x ∈ A) (hz : z ∈ A)
    (h : π x ⤳ π z) : x ⤳ z := by
  have cl := π.isClosedMap _ (isClosed_closure (s:={x}))
  obtain ⟨w,hw,e⟩ := h.mem_closed cl (Set.mem_image_of_mem _ (subset_closure rfl))
  have t := specializes_iff_mem_closure.mpr hw
  rwa [← bij.injOn (t.mem_closed ca hx) hz e]

include ca bij in
theorem maximal_iff {x : X} (hx : x ∈ A) :
    maximalIn A x ↔ maximalIn B (π x) := by
  constructor
  · intro h
    refine ⟨bij.mapsTo hx,fun y hy e => ?_⟩
    obtain ⟨z,hz,rfl⟩ := bij.surjOn hy
    exact congrArg π (h.2 z hz (reflects_specialization π ca bij hz hx e))
  · intro h
    exact ⟨hx,fun z hz e => bij.injOn hz hx
      (h.2 _ (bij.mapsTo hz) (e.map π.continuous))⟩

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

omit [AlgebraicGeometry.IsNoetherian Y] in
include ca in
theorem supported {x : X} (h : x ∈ (components A).support) : maximalIn A x := by
  by_contra e
  exact (Finsupp.mem_support_iff.mp h) ((components_value ca x).trans (if_neg e))

include ca cb bij one in
theorem image_components :
    pushCycle π (components A) = components B := by
  conv => lhs; rw [← Finsupp.sum_single (components A)]
  rw [Finsupp.sum,map_sum]
  ext y
  rw [Finsupp.finsetSum_apply,components_value cb]
  split
  · rename_i h
    obtain ⟨x,hx,rfl⟩ := bij.surjOn h.1
    have mx := (maximal_iff π ca bij hx).mpr h
    have c : components A x = 1 := (components_value ca x).trans (if_pos mx)
    rw [Finset.sum_eq_single_of_mem x (Finsupp.mem_support_iff.mpr (by rw [c]; decide)),
      pushCycle_single,Finsupp.single_eq_same,one x hx,c]
    · simp
    intro z hz ne
    rw [pushCycle_single,Finsupp.single_eq_of_ne (fun e => ne (bij.injOn (supported ca hz).1 hx e.symm))]
  · rename_i h
    apply Finset.sum_eq_zero
    intro x hx
    have mx := supported ca hx
    have ne : y ≠ π x := by
      rintro rfl
      exact h ((maximal_iff π ca bij mx.1).mp mx)
    rw [pushCycle_single,Finsupp.single_eq_of_ne ne]

#print axioms image_components

include ca cb bij one in
theorem image_part {k n : ℕ} (dim : PushDimension π k)
    (height : ∀ x, maximalIn A x → Order.coheight x = ((n+k : ℕ) : ℕ∞)) :
    pushCycle π (components A) = part n (components B) := by
  rw [image_components π ca cb bij one]
  ext y
  rw [part_apply]
  split
  · rfl
  rename_i ne
  rw [components_value cb,if_neg]
  intro h
  obtain ⟨x,hx,rfl⟩ := bij.surjOn h.1
  have e := height x ((maximal_iff π ca bij hx).mpr h)
  rw [dim x (by rw [one x hx]; decide),Nat.cast_add] at e
  exact ne (WithTop.add_right_cancel (ENat.natCast_ne_top k) e)

include ca cb bij one in
theorem proper_components (hf : DivisorCriterion π) (m : ℤ) {k n : ℕ} (dim : PushDimension π k)
    (height : ∀ x, maximalIn A x → Order.coheight x = ((n+k : ℕ) : ℕ∞)) :
    properPush π hf m (cl m (components A)) = cl m (part n (components B)) := by
  rw [← image_part π ca cb bij one dim height]
  rfl

#print axioms proper_components

end H4.Stacks433.EulerGeometry.LocalCut
end
