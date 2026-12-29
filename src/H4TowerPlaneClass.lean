import H4TowerPlanePivot
import H4EulerSpreadIdeal

/-! # 二重の切断の基本類を被約閉埋め込みに移す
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
open H4.LM.Bertini H4.Work.T04.Surface IsLocalRing
open scoped Classical
variable [IsIntegral X] [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i]
    {p : X ⟶ Spec (.of k)} [Smooth p] [AlgebraicGeometry.IsNoetherian X]

theorem generic_kernel :
    RingHom.ker (i.stalkMap (genericPoint Y)).hom = maximalIdeal (LocalRing (i (genericPoint Y))) := by
  have h : maximalIdeal (LocalRing (genericPoint Y)) = ⊥ := by
    rw [← (point_max (specializes_refl _)).mpr rfl,generic_zero]
  rw [RingHom.ker_eq_comap_bot,← h,maximalIdeal_comap]

theorem generic_codimension (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] {n : ℕ}
    (dim : (Order.height (genericPoint X)).toNat =
      (Order.height (genericPoint Y)).toNat + n) :
    Order.coheight (i (genericPoint Y)) = n := by
  let z := i (genericPoint Y)
  have h := Low.height_add p z
  have x : Order.height (genericPoint X) ≠ ⊤ := by rw [ResidueHeight.tr_point p];simp
  have y : Order.height z ≠ ⊤ := by rw [ResidueHeight.tr_point p];simp
  have b : Order.coheight z ≠ ⊤ := by
    intro e
    apply x
    rw [← h,e,add_top]
  have e := congrArg ENat.toNat h
  rw [ENat.toNat_add y b,dim,show Order.height z = Order.height (genericPoint Y) from closed_height _ _] at e
  change Order.coheight z = _
  rw [← ENat.coe_toNat b,Nat.add_left_cancel e]

variable {ι : Type} [Fintype ι] (q : QuasiProjective p) {L : Line X}
    (r : ι → Values X) (hr : ∀ j, L.IsSection (r j))

include hr in
/-- Read the double class from the relation at the generic point of the
closed immersion. The pivot may vanish on any proper closed subset. -/
theorem doubled {d t : LocalRing (i (genericPoint Y))}
    {x : ι → LocalRing (i (genericPoint Y))}
    (dim : (Order.height (genericPoint X)).toNat =
      (Order.height (genericPoint Y)).toNat + Fintype.card ι)
    (red : Ideal.span (insert t (Set.range fun j => r j (i (genericPoint Y)))) =
      RingHom.ker (i.stalkMap (genericPoint Y)).hom)
    (hd : IsUnit d) (hx : ∃ j, IsUnit (x j))
    (sq : (∑ j, x j * r j (i (genericPoint Y))) + d * t^2 = 0)
    (cover : ∀ z : X, (∀ j, ¬ IsUnit (r j z)) → z ∈ Set.range i) (m : ℤ) :
    (first L q m ^ Fintype.card ι) (prime m (genericPoint X)) =
      (2 : ℤ) • closedPush i m (prime m (genericPoint Y)) := by
  let z := i (genericPoint Y)
  obtain ⟨b,hb⟩ := hx
  let y := fun j => r j z
  let a := fun j => if j = b then t else y j
  have := Hironaka.isRegularLocalRing_stalk_of_smooth p z
  rw [show closedPush i m (prime m (genericPoint Y)) = prime m z from closedPush_single i m _ 1]
  refine double_at r z a b (fun j e => (if_neg e).symm) ?_ q hr
    (generic_codimension i p dim)
    ((pivot_span x y d t sq b hb).trans (red.trans (generic_kernel i))) ?_ m
  · intro I mem
    simp only [a,if_pos rfl]
    exact pivot_power x y d t sq b hb hd I (fun j e => by simpa [a,e] using mem j e)
  intro v hv
  obtain ⟨w,rfl⟩ := cover v hv
  exact (genericPoint_specializes w).map i.continuous

#print axioms generic_kernel
#print axioms generic_codimension
#print axioms doubled
end H4.Stacks433.Plane
end
