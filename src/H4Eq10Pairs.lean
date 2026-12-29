import H4Eq10Triple
import H4Eq10Push

/-! # 法束の比較に使う平面と指定点の偏極対 -/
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

variable {n : ℕ}

theorem pair_family [Fintype ι] (size : Fintype.card ι = n+1) (x s : ι → Values X)
    (hx : ∀ j, L.IsSection (x j)) (hs : ∀ j, L.IsSection (s j))
    (gen : ∀ t, ∃ j, IsUnit (x j (i t))) (eq : Plane.Equations i s)
    (orth : ∀ z, ∑ j, x j z * s j z = 0) :
    ∃ u v : Family X n, (∀ j, L.IsSection (u j)) ∧ (∀ j, L.IsSection (v j)) ∧
      Spans (Homogeneous.read i u) ∧ Plane.Equations i v ∧ Polar.form u v = 0 := by
  let e := (Fintype.equivFinOfCardEq size).symm
  refine ⟨x ∘ e,s ∘ e,fun j => hx _,fun j => hs _,?_,?_,?_⟩
  · intro t
    obtain ⟨l,hl⟩ := gen t
    obtain ⟨j,rfl⟩ := e.surjective l
    exact ⟨j,hl.map (i.stalkMap t).hom⟩
  · intro t
    rw [eq t]
    apply congrArg Ideal.span
    ext a
    exact ⟨by rintro ⟨j,rfl⟩; obtain ⟨l,rfl⟩ := e.surjective j; exact ⟨l,rfl⟩,
      by rintro ⟨l,rfl⟩; exact ⟨e l,rfl⟩⟩
  funext z
  exact (Equiv.sum_comp e (fun j => x j z * s j z)).trans (orth z)

def dualZ (p : X ⟶ Spec (.of k)) (d : Fin 8 → k) (a : Axis → Values X) (j : Fin 8) :
    Values X := fun z => κ p z (d j) * a (az j) z

variable [IsClosedImmersion i] (h : Grid p L d a)

include h in
theorem plane_pair (eq : Plane.Equations i (planeEq a)) :
    ∃ u v : Family X 11, (∀ j, L.IsSection (u j)) ∧ (∀ j, L.IsSection (v j)) ∧
      Spans (Homogeneous.read i u) ∧ Plane.Equations i v ∧ Polar.form u v = 0 := by
  apply pair_family (by simp) (Sum.elim (dualZ p d a) (a ∘ ax))
    (planeEq a) _ (fun j => h.regular (planeId j)) _ eq
  · intro z
    rw [Fintype.sum_sum_type,add_comm]
    simpa only [dualZ,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,quad,planeEq,planeId,
      mul_assoc,← sq] using h.relation z
  · rintro (j|j)
    · exact section_scale p _ (h.regular _)
    exact h.regular _
  intro t
  obtain ⟨j,hj⟩ := h.pivot (on_plane eq t)
  exact ⟨.inr j,hj⟩

include h in
theorem point_pair (m : Marked a i) :
    ∃ u v : Family X 14, (∀ j, L.IsSection (u j)) ∧ (∀ j, L.IsSection (v j)) ∧
      Spans (Homogeneous.read i u) ∧ Plane.Equations i v ∧ Polar.form u v = 0 := by
  have hs : ∀ j, L.IsSection (pointEq a j) := fun j => h.regular (pointId j)
  apply pair_family (by simp)
    (Sum.elim (Sum.elim (dualZ p d a) (fun _ => 0)) (a ∘ ay)) (pointEq a)
    _ hs _ (m.scheme.ideal hs)
  · intro z
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,add_comm]
    have e (j : Fin 4) : a (ay j) z * a (ax j) z = a (ax j) z * a (ay j) z := mul_comm _ _
    simpa only [dualZ,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,quad,pointEq,pointId,
      keep,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,e,mul_assoc,← sq] using h.relation z
  · rintro ((j|j)|j)
    · exact section_scale p _ (h.regular _)
    · have z := section_scale p (0:k) (h.regular (ay 0))
      simpa using! z
    exact h.regular _
  intro t
  exact ⟨.inr 0,h.pole_unit (fun j unit => (unit.map (i.stalkMap t).hom).ne_zero
    (m.scheme.zero j t))⟩

#print axioms plane_pair
#print axioms point_pair
end H4.Stacks433.Eq10
end
