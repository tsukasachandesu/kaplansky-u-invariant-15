import H4Eq10Lists
import H4Eq10Rank
import H4EulerSpreadIdeal
import H4SeedRegularIAS

/-! # 平面逆像の局所イデアルと滑らかさ。整性を仮定しない -/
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

theorem Grid.pivot (h : Grid p L d a) {z : X}
    (hz : ∀ l, ¬ IsUnit (planeEq a l z)) : ∃ j, IsUnit (a (ax j) z) := by
  obtain ⟨j,u⟩ := h.spans z
  rcases j with j|j|l
  · exact ⟨j,u⟩
  · exact (hz (.inr j) u).elim
  exact (hz (.inl l) u).elim

theorem Grid.pole_unit (h : Grid p L d a) {z : X}
    (hz : ∀ l, ¬ IsUnit (pointEq a l z)) : IsUnit (a (ay 0) z) := by
  obtain ⟨j,u⟩ := h.spans z
  by_cases hj : j = ay 0
  · exact hj ▸ u
  exact ((pole_indices (t:=fun j => a j z) (fun b => ¬ IsUnit b)).mpr hz j hj u).elim

theorem short_of_plane {z : X} {P : LocalRing z → Prop} (j : Fin 4)
    (h : ∀ l, P (planeEq a l z)) (l : Short) : P (a (keep j l) z) := by
  rcases l with l|l
  · exact h (.inl l)
  exact h (.inr (j.succAbove l))

theorem Grid.pivot_ideal (h : Grid p L d a) {z : X} {j : Fin 4} (u : IsUnit (a (ax j) z))
    (I : Ideal (LocalRing z)) (hs : ∀ l, a (keep j l) z ∈ I) :
    ∀ l, planeEq a l z ∈ I := by
  have e := h.relation z
  unfold quad at e
  rw [Fin.sum_univ_succAbove _ j,add_assoc] at e
  have eq : a (ay j) z ∈ I := by
    apply (I.unit_mul_mem_iff_mem u).mp
    rw [eq_neg_of_add_eq_zero_left e]
    refine I.neg_mem (I.add_mem (I.sum_mem fun l _ => I.mul_mem_left _ (hs (.inr l)))
      (I.sum_mem fun l _ => I.mul_mem_left _ ?_))
    rw [pow_two]
    exact I.mul_mem_left _ (hs (.inl l))
  rintro (l|l)
  · exact hs (.inl l)
  by_cases hl : l = j
  · subst l; exact eq
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hl
  exact hs (.inr b)

theorem Grid.pivot_span (h : Grid p L d a) {z : X} {j : Fin 4} (u : IsUnit (a (ax j) z)) :
    Ideal.span (Set.range fun l => planeEq a l z) =
      Ideal.span (Set.range fun l => a (keep j l) z) := by
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ ⟨l,rfl⟩
  · exact h.pivot_ideal u (Ideal.span (Set.range fun l => a (keep j l) z))
      (fun l => Ideal.subset_span ⟨l,rfl⟩) l
  exact short_of_plane (a:=a) (z:=z) (P:=fun x =>
    x ∈ Ideal.span (Set.range fun l => planeEq a l z)) j (fun l => Ideal.subset_span ⟨l,rfl⟩) l

open Hironaka
variable [IsClosedImmersion i]

theorem GeneralPosition.plane_dimension [Smooth p] (h : GeneralPosition p L d a c)
    (eq : IsZeroScheme i (planeEq a)) (t : Y) :
    IsRegularLocalRing (LocalRing t) ∧
      ringKrullDim (LocalRing t) + 11 = ringKrullDim (LocalRing (i t)) := by
  have := isRegularLocalRing_stalk_of_smooth p (i t)
  have reg : ∀ l, L.IsSection (planeEq a l) := fun l => h.regular (planeId l)
  have hz := (eq.support reg (i t)).mp ⟨t,rfl⟩
  obtain ⟨j,hj⟩ := h.pivot hz
  have free := h.plane j _ hj (short_of_plane (a:=a) (P:=fun x => ¬ IsUnit x) j hz)
  have w := free.dimension (i.stalkMap t).hom (i.stalkMap_surjective t)
    ((eq.ideal reg t).trans (h.pivot_span hj))
  simpa [Short] using w

theorem GeneralPosition.plane_smooth [CharZero k] [Smooth p] (h : GeneralPosition p L d a c)
    (eq : IsZeroScheme i (planeEq a)) : Smooth (i ≫ₘ p) :=
  RegularIAS.smooth_of_regular_stalks _ fun t => (h.plane_dimension eq t).1

#print axioms GeneralPosition.plane_dimension
#print axioms GeneralPosition.plane_smooth
end H4.Stacks433.Eq10
end
