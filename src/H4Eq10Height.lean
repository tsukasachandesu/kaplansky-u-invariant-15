import H4Eq10Plane
import H4EulerLocalPush
import H4Work10SourceComponents

/-! # 点ごとの余次元差と既約成分の一般点 -/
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
open Spread Transverse
variable {c : Fin 3 → k}
open LocalCut Hironaka H4.Work.T17 H4.LM.BaseChange
open scoped Classical

theorem rank_diff {R S : Type} [CommRing R] [CommRing S] [IsRegularLocalRing R]
    [IsRegularLocalRing S] {n : ℕ} (h : ringKrullDim S + n = ringKrullDim R) :
    (maximalIdeal R).spanFinrank = (maximalIdeal S).spanFinrank + n := by
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal,← IsRegularLocalRing.spanFinrank_maximalIdeal] at h
  exact_mod_cast h.symm

theorem maximal_range [IsClosedImmersion i] (t : Y) :
    maximalIn (Set.range i) (i t) ↔ maximalIn Set.univ t :=
  (LocalCut.maximal_iff i (B:=Set.range i) isClosed_univ (Set.BijOn.mk (fun x _ => ⟨x,rfl⟩) i.injective.injOn
    (by rintro _ ⟨y,rfl⟩; exact ⟨y,trivial,rfl⟩)) (Set.mem_univ _)).symm

theorem support_iff [AlgebraicGeometry.IsNoetherian X] {C : Set X} (cl : IsClosed C) (x : X) :
    x ∈ (components C).support ↔ maximalIn C x := by
  rw [Finsupp.mem_support_iff,components_value cl]
  split <;> simp_all

variable [IsClosedImmersion i] [Smooth p] (h : GeneralPosition p L d a c)
    (eq : IsZeroScheme i (planeEq a))

include h eq in
theorem plane_height (t : Y) :
    Order.coheight (i t) = Order.coheight t + 11 := by
  have ht := (h.plane_dimension eq t).2
  rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight] at ht
  apply WithBot.coe_injective
  rw [WithBot.coe_add]
  exact ht.symm

include h eq in
theorem plane_rank (t : Y) :
    (maximalIdeal (LocalRing (i t))).spanFinrank = (maximalIdeal (LocalRing t)).spanFinrank + 11 := by
  have := isRegularLocalRing_stalk_of_smooth p (i t)
  have := (h.plane_dimension eq t).1
  exact rank_diff (n:=11) (by simpa using (h.plane_dimension eq t).2)

include h eq in
theorem plane_codim {z : X} (hz : maximalIn (Set.range i) z) : Order.coheight z = 11 := by
  obtain ⟨t,rfl⟩ := hz.1
  have mt := (maximal_range t).mp hz
  rw [plane_height h eq, Order.coheight_eq_zero.mpr (show IsMax t from
    fun y e => (mt.2 y trivial e).le),zero_add]

include h eq in
theorem plane_minimal {z : X} (hz : z ∈ Set.range i) (hc : Order.coheight z ≤ 11) :
    maximalIn (Set.range i) z := by
  obtain ⟨t,rfl⟩ := hz
  rw [plane_height h eq] at hc
  have ht : Order.coheight t = 0 := by
    have hle : Order.coheight t + 11 ≤ 0 + 11 := by simpa using hc
    exact bot_unique (WithTop.add_le_add_iff_right (by simp : (11:ℕ∞) ≠ ⊤) |>.mp hle)
  exact (maximal_range t).mpr ⟨trivial,fun y _ e =>
    (Specializes.antisymm e ((Order.coheight_eq_zero.mp ht) e)).eq⟩

#print axioms plane_codim
#print axioms plane_minimal
end H4.Stacks433.Eq10
end
