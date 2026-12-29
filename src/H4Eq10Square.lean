import H4Eq10Pivot
import H4TowerPlanePivot

/-! # 直交関係から最後の一式の平方を抽出する -/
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

abbrev Eleven := Fin 4 ⊕ Fin 7
abbrev lastV : Eleven := .inl 0

theorem card_eleven : Fintype.card Eleven = 11 := by simp [Eleven]

variable (p : X ⟶ Spec (.of k)) (a : Axis → Values X) (b : Fin 3 → k)

def thick : Eleven → Values X :=
  Sum.elim (Fin.cases (a (ay 0)) (fun j =>
    a (ay j.succ) - fun z => κ p z (b j) * a (ay 0) z)) (fun j => a (az j.succ))

def weights (d : Fin 8 → k) (z : X) : Eleven → LocalRing z :=
  Sum.elim (Fin.cases (pivot p a b z) (fun j => a (ax j.succ) z))
    (fun j => κ p z (d j.succ) * a (az j.succ) z)

variable {p a}

theorem Grid.thick_regular (h : Grid p L d a) (j : Eleven) : L.IsSection (thick p a b j) := by
  rcases j with j|j
  · cases j using Fin.cases with
    | zero => exact h.regular _
    | succ j => exact section_sub (h.regular _) (section_scale p _ (h.regular _))
  exact h.regular _

theorem Grid.square (h : Grid p L d a) (z : X) :
    (∑ j, weights p a b d z j * thick p a b j z) + κ p z (d 0) * a (az 0) z ^ 2 = 0 := by
  have hq := h.relation z
  unfold quad at hq
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (n:=7)] at hq
  rw [Fintype.sum_sum_type,Fin.sum_univ_succ]
  simp only [weights,thick,Sum.elim_inl,Sum.elim_inr,Fin.cases_zero,Fin.cases_succ,
    Eq10.pivot,Pi.sub_apply,add_mul,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
  simp only [Function.comp_apply] at hq
  conv_rhs => rw [← hq]
  have e (j : Fin 3) : κ p z (b j) * a (ax j.succ) z * a (ay 0) z =
      a (ax j.succ) z * (κ p z (b j) * a (ay 0) z) := by ring
  simp only [e]
  simp only [mul_assoc,← sq]
  ring

theorem thick_span (z : X) :
    Ideal.span (insert (a (az 0) z) (Set.range (fun j => thick p a b j z))) =
    Ideal.span (Set.range (fun l => planeEq a l z)) := by
  let I := Ideal.span (insert (a (az 0) z) (Set.range (fun j => thick p a b j z)))
  let J := Ideal.span (Set.range (fun l => planeEq a l z))
  have hi (j : Eleven) : thick p a b j z ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j,rfl⟩)
  have hj (l : PlaneIndex) : planeEq a l z ∈ J := Ideal.subset_span ⟨l,rfl⟩
  refine le_antisymm (Ideal.span_le.mpr (Set.insert_subset (hj (.inl 0)) ?_)) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨j|j,rfl⟩
    · cases j using Fin.cases with
      | zero => exact hj (.inr 0)
      | succ j => exact J.sub_mem (hj (.inr j.succ)) (J.mul_mem_left _ (hj (.inr 0)))
    exact hj (.inl j.succ)
  rintro _ ⟨l|l,rfl⟩
  · cases l using Fin.cases with
    | zero => exact Ideal.subset_span (Set.mem_insert _ _)
    | succ l => exact hi (.inr l)
  cases l using Fin.cases with
  | zero => exact hi lastV
  | succ l =>
    change a (ay l.succ) z ∈ I
    exact (I.sub_mem_iff_left (I.mul_mem_left (κ p z (b l)) (hi lastV))).mp (hi (.inl l.succ))

#print axioms Grid.square
#print axioms thick_span
end H4.Stacks433.Eq10
end
