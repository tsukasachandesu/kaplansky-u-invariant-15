import H4A5Section

/-! # A5　素サイクル上の法直線の切断を局所の位数で判定する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

open H4.Generic Topology

section
variable {T : Scheme.{0}} [AlgebraicGeometry.IsNoetherian T]
    (L : H4.Generic.Cycles.Frames T) (x z : T)

/-- 有理切断の局所表示の位数が z で 1、それ以外の余次元 1 の点では 0。 -/
def SimpleZero : Prop :=
  ∃ u : (LocalRing x)ˣ, ∀ y : T, ∀ h : y ⋖ x,
    ordAt h ((L.ratioUnit h.1.le).mul u.isUnit) = (Finsupp.single z (1 : ℤ)) y

theorem first_of_simple (hz : z ⋖ x) (h : SimpleZero L x z) (m : ℤ) :
    prime m z = L.firstPrime m x := by
  obtain ⟨u,hu⟩ := h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply AddSubgroup.subset_closure
  refine Or.inl ⟨x,u.val,u.isUnit,?_,?_⟩
  · intro y hy
    by_contra bad
    have ne : y ≠ z := by rintro rfl; exact bad hz
    exact hy (by rw [Finsupp.sub_apply,Finsupp.single_eq_of_ne ne,L.frameAway bad,sub_zero])
  · intro y e
    have w := hu y e
    rw [ordAt_mul e (L.ratioUnit e.1.le) u.isUnit] at w
    rw [Finsupp.sub_apply,L.frameAt e,← w,add_sub_cancel_left]
    exact ordAt_spec e u.isUnit
end

variable {W : Source p} (c : Component p W)

theorem cut_covers (y : c.D.Y) :
    cutMap M c (Flag.liftPoint (M c.D).1.space.f y) ⋖
      Flag.liftPoint (M W).1.space.f (c.i y) := by
  have := c.closed
  have := source_noetherian p W
  have := source_noetherian p c.D
  let A := (M W).1
  let B := (M c.D).1
  let z := Flag.liftPoint B.space.f y
  let x := Flag.liftPoint A.space.f (c.i y)
  have le : cutMap M c z ≤ x := by
    apply (Flag.le_lift A.space.f _ _).mpr
    apply le_of_eq
    have e : cutMap M c ≫ₘ A.space.f = B.space.f ≫ₘ c.i := (exists_cut_map M c).choose_spec.2.1
    change (cutMap M c ≫ₘ A.space.f) z = _
    rw [e,Scheme.Hom.comp_apply]
    unfold z
    rw [Flag.projection]
  have ht : Order.height (cutMap M c z) + 1 = Order.height x := by
    have e : c.D.dim + 1 = W.dim := c.codim
    unfold x z
    rw [closed_height,A4.lift_height B.space ((smooth_dimensions p M c.D).1),
      A4.lift_height A.space ((smooth_dimensions p M W).1),closed_height]
    change Order.height y + (c.D.dim : ℕ∞) + 1 = Order.height y + (W.dim : ℕ∞)
    rw [← e,Nat.cast_add,Nat.cast_one,add_assoc]
  have hn : Order.height x ≠ ⊤ := by
    rw [ResidueHeight.tr_point (A.space.f ≫ₘ W.f ≫ₘ p)]
    simp
  have lt : cutMap M c z < x := by
    refine lt_of_le_not_ge le fun he => ?_
    have e : cutMap M c z = x := (Specializes.antisymm he le).eq
    rw [e] at ht
    exact ((ENat.lt_add_one_iff hn).mpr le_rfl).ne ht.symm
  refine ⟨lt,fun t h h' => ?_⟩
  have bad := (add_le_add_left (Order.height_add_one_le h) 1).trans (Order.height_add_one_le h')
  rw [ht] at bad
  exact (not_lt_of_ge bad) ((ENat.lt_add_one_iff hn).mpr le_rfl)

/-- 計算すべき対象は一般点での一つの単元とその各局所表示の位数。 -/
def NormalOrder : Prop :=
  ∀ {W : Source p} {l : Line W.Y} (c : Component p W), Normal l c →
    letI := source_noetherian _ (M W).1.space
    ∀ y : c.D.Y,
      SimpleZero (frames ((M W).1.hyperplane.tensor (l.pull (M W).1.space.f)))
        (Flag.liftPoint (M W).1.space.f (c.i y)) (cutMap M c (Flag.liftPoint (M c.D).1.space.f y))

theorem single_of_order (h : NormalOrder M) : SingleCut M := by
  intro W l c hc y
  have := source_noetherian p W
  have := source_noetherian p c.D
  have := source_noetherian _ (M W).1.space
  have := source_noetherian _ (M c.D).1.space
  unfold pullB c₁ Work.T06.first
  rw [flatPull_prime,flatPull_prime,Work.T04.first_prime]
  have e := first_of_simple _ _ _ (cut_covers M c y) (h c hc y) 8
  exact (closedPush_single (cutMap M c) 8 _ 1).trans e

theorem whitney_of_order [QuasiCompact p] [CompactSpace P] (h : NormalOrder (models p)) :
    Whitney (chernData (models p)) := whitney_of_cut (single_of_order _ h)

#print axioms cut_covers
#print axioms whitney_of_order
end H4.Stacks433.A5
end
