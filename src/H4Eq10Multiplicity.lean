import H4Eq10Square
import H4Eq10Double

/-! # 二重平面の Chow 類 -/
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

variable (h : Grid p L d a) (b : Fin 3 → k)

include h in
theorem thick_support (hd : d 0 ≠ 0) : locus (thick p a b) ⊆ locus (planeEq a) := by
  intro z hz j
  let m := maximalIdeal (LocalRing z)
  have hv : ∀ l, thick p a b l z ∈ m := hz
  have unit : IsUnit (κ p z (d 0)) := (isUnit_iff_ne_zero.mpr hd).map _
  have ht : a (az 0) z ∈ m := by
    apply (maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem 2
    apply (m.unit_mul_mem_iff_mem unit).mp
    have sq := h.square b z
    exact (m.add_mem_iff_right (m.sum_mem fun l _ => m.mul_mem_left (weights p a b d z l)
      (hv l))).mp (sq.symm ▸ m.zero_mem)
  have le : Ideal.span (Set.range (fun l => planeEq a l z)) ≤ m := by
    rw [← thick_span (p:=p) b z]
    exact Ideal.span_le.mpr (Set.insert_subset ht (Set.range_subset_iff.mpr hv))
  exact le (Ideal.subset_span ⟨j,rfl⟩)

variable [IsClosedImmersion i] [Smooth p] (u : GeneralPosition p L d a c)
    (eq : IsZeroScheme i (planeEq a))

include u eq in
/-- 共通ピボットが消える閉集合は、十一回の切断の次数には現れない。 -/
theorem pivot_codim [Infinite k] [AlgebraicGeometry.IsNoetherian X] :
    ∃ B, ∀ z ∈ Set.range i, ¬ IsUnit (pivot p a B z) → 11 < Order.coheight z := by
  have cl := i.isClosedMap.isClosed_range
  have hs : ∀ l, L.IsSection (planeEq a l) := fun l => u.regular (planeId l)
  obtain ⟨B,hb⟩ := common_pivot u.toGrid (components (Set.range i)).support
    (fun z hz => (eq.support hs z).mp ((support_iff cl z).mp hz).1)
  refine ⟨B,fun z hz bad => lt_of_not_ge fun low => bad ?_⟩
  exact hb z ((support_iff cl z).mpr (plane_minimal u eq hz low))

include u eq in
theorem thick_parameters [CharZero k] (t : Y) (unit : IsUnit (pivot p a b (i t))) :
    Free (fun l => if l = lastV then a (az 0) (i t) else thick p a b l (i t)) := by
  have := u.plane_smooth eq
  have := isRegularLocalRing_stalk_of_smooth p (i t)
  have := isRegularLocalRing_stalk_of_smooth (i ≫ₘ p) t
  apply Spread.equations (i.stalkMap t).hom (i.stalkMap_surjective t)
  · have w := Plane.pivot_span _ _ _ _ (u.square b (i t)) lastV unit
    rw [thick_span] at w
    refine (eq.ideal (L:=L) (fun l => u.regular (planeId l)) t).trans (w.symm.trans ?_)
    congr 2
    funext j
    by_cases hj : j = lastV <;> simp [hj]
  rw [card_eleven]
  exact plane_rank u eq t

variable [CharZero k] (W : Source q) {g : Y ⟶ W.Y} [IsClosedImmersion g]
    {M : Line W.Y} {v : Axis → Values W.Y}

theorem double_power (h : GeneralPosition (W.f ≫ₘ q) M d v c)
    (eq : IsZeroScheme g (planeEq v)) (hd : d 0 ≠ 0) :
    letI := source_noetherian q W
    (c₁ W 8 M ^ 11) (prime 8 (genericPoint W.Y)) = (2 : ℤ) • reduced (Set.range g) := by
  have := source_noetherian q W
  have cl := g.isClosedMap.isClosed_range
  have hs : ∀ l, M.IsSection (planeEq v l) := fun l => h.regular (planeId l)
  obtain ⟨B,hb⟩ := pivot_codim h eq
  rw [← card_eleven]
  apply double_components W (h.thick_regular B) cl lastV
  · intro z hz cod
    apply plane_minimal h eq ((eq.support hs z).mpr (thick_support h.toGrid B hd hz))
    simpa only [card_eleven,Nat.cast_ofNat] using cod
  intro z hz
  have hu : IsUnit (pivot (W.f ≫ₘ q) v B z) := by
    by_contra bad
    exact (hb z hz.1 bad).not_ge (plane_codim h eq hz).le
  obtain ⟨t,rfl⟩ := hz.1
  refine ⟨_,thick_parameters B h eq t hu,fun j hj => (if_neg hj).symm,?_⟩
  intro I hm
  rw [if_pos rfl]
  apply Plane.pivot_power _ _ _ _ (h.square B (g t)) lastV hu ((isUnit_iff_ne_zero.mpr hd).map _) I
  intro j hj
  simpa only [if_neg hj] using hm j hj

#print axioms double_power
end H4.Stacks433.Eq10
end
