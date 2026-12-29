import H4A5Factor
import H4A5Transition

/-! # A5　法完全列の Whitney 公式と補正順像の閉性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000


open H4.Generic Hironaka Topology IsLocalRing
namespace Conormal
variable {k : Type} [Field k] {n m : ℕ}

variable {P : Scheme.{0}} {p : P ⟶ Spec (.of k)} [CharZero k] [Smooth p]
    (M : Models p) {W : Source p} {c : Component p W}

/-- 零点が閉部分の射影束を経由すれば、そこでのファイバーの一般点の特殊化である。 -/
theorem below (y : c.D.Y) {w : (M W).1.space.Y} {I : Ideal (LocalRing w)}
    (h : Lies (cutMap M c) w I) (he : (M W).1.space.f w ≤ c.i y) :
    w ≤ cutMap M c (Flag.liftPoint (M c.D).1.space.f y) := by
  have := c.closed
  have := source_noetherian p c.D
  have := source_noetherian _ (M c.D).1.space
  obtain ⟨v,rfl,_⟩ := h
  suffices hh : v ≤ Flag.liftPoint (M c.D).1.space.f y from
    Specializes.map hh (cutMap M c).continuous
  apply (Flag.le_lift _ _ _).mpr
  apply c.i.isEmbedding.toIsInducing.specializes_iff.mp
  change ((M c.D).1.space.f ≫ₘ c.i) v ≤ c.i y
  rw [← (exists_cut_map M c).choose_spec.2.1]
  exact he

variable [IsIntegral P]

theorem normal_equation : NormalEquation M := by
  intro W l c hc y
  obtain ⟨t,ht⟩ := good_of_normal hc
  have := c.closed
  have := source_noetherian p W
  have := source_noetherian p c.D
  let A := (M W).1
  let B := (M c.D).1
  have := source_noetherian _ A.space
  have := source_noetherian _ B.space
  let x := Flag.liftPoint A.space.f (c.i y)
  let b := Flag.liftPoint B.space.f y
  let r := cutMap M c
  let z := r b
  have ex : A.space.f x = c.i y := Flag.projection _ _
  have hx : A.space.f x ∈ l.chart (c.i y) := by rw [ex]; exact l.mem _
  have adj : z ⋖ x := cut_covers M c y
  have unit : IsUnit (linear (c:=c) M t y x hx) := by
    by_contra bad
    have van : vanishing (specializes_refl x) ≤ maximalIdeal (LocalRing x) := by
      simp [vanishing,germ]
    have a := lies_zero ht M ex y x (maximalIdeal _) (maximalIdeal.isMaximal _).ne_top
      (specializes_refl x) van hx ((mem_maximalIdeal _).mpr bad)
    exact adj.1.not_ge (below (c:=c) M y a (le_of_eq ex))
  have gu : IsUnit (coord (c:=c) M t y x hx) := unit.mul (Units.isUnit _)
  refine ⟨gu.unit,fun w h => ?_⟩
  have spec : c.i y ⤳ A.space.f w := by
    rw [← ex]
    exact Specializes.map h.1.le A.space.f.continuous
  obtain ⟨j,_,ej⟩ := c.i.isClosedMap.specializingMap spec
  have hw : A.space.f w ∈ l.chart (c.i j) := by rw [← ej]; exact l.mem _
  have pr : (vanishing h.1.le).IsPrime := Ideal.comap_isPrime _ _
  have van := le_maximalIdeal pr.ne_top
  refine ⟨coord (c:=c) M t j w hw,compatible ht M h.1.le j y ex ej.symm hw hx,?_,?_⟩
  · change w = z → _
    intro hz
    subst w
    let d := linear (c:=c) M t j z hw
    let I := vanishing h.1.le ⊔ Ideal.span {d}
    have hi : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      (sup_le van ((Ideal.span_singleton_le_iff_mem _).mpr
        ((mem_maximalIdeal _).mpr (on_image ht M b j hw))))
    have lies := lies_zero ht M ex j z I hi h.1.le le_sup_left hw
      (show d ∈ I from (le_sup_right : Ideal.span {d} ≤ I) (Ideal.mem_span_singleton_self _))
    rw [coord,Ideal.span_singleton_mul_right_unit (Units.isUnit _)]
    exact maximal_at_lift c.i A.space.f B.space.f r (exists_cut_map M c).choose_spec.2.1
      y ex h.1.le hi le_sup_left lies
  · intro ne
    suffices a : IsUnit (linear (c:=c) M t j w hw) from a.mul (Units.isUnit _)
    by_contra bad
    have lies := lies_zero ht M ex j w (maximalIdeal _) (maximalIdeal.isMaximal _).ne_top
      h.1.le van hw ((mem_maximalIdeal _).mpr bad)
    have le : w ≤ z := below (c:=c) M y lies spec
    exact h.2 (lt_of_le_not_ge le fun e => ne (Specializes.antisymm e le).eq) adj.1

end Conormal

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p]

theorem single_cut (M : Models p) : SingleCut M :=
  single_of_order _ (order_of_equation _ (Conormal.normal_equation M))

theorem normal_whitney (M : Models p) : NormalWhitney M projections :=
  normal_of_source _ (source_of_moments _ (moments_of_cut _ (single_cut M)))

variable [QuasiCompact p] [CompactSpace P]

theorem smooth_whitney : Whitney (chernData (models p)) :=
  whitney_of_cut (single_cut _)

theorem smooth_closed (W : Source p) (ls : List (Line W.Y)) :
    let D := chernData (models p)
    send D W (Work.T06.act W ls (fundamental D W)) ∈ (corrected D.terms).M
      (Corrected.codim W + ls.length) :=
  closed_of_cut (single_cut _) W ls

#print axioms normal_whitney
#print axioms smooth_whitney
#print axioms smooth_closed
end H4.Stacks433.A5
end
