import H4EulerOrderedExpansion
import H4EulerSpreadPullback

/-! # 補正類への超平面作用と点の補正類からの単項式の実現 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated
open H4.Work.T09.GrNumbers.Ordered
open scoped Classical
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Lines
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000
variable {n : ℕ} {d : ℤ} {p u w : Coeff}
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3

theorem line_closed {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
    {s : X ⟶ Spec (.of K)} [Smooth s] [QuasiCompact s] [AlgebraicGeometry.IsNoetherian X]
    (q : QuasiProjective s) (l : Line X) {z : Carrier X}
    (hz : z ∈ (corrected (H4.Stacks433.B.canonical s)).M d) :
    H (Work.T06.first l q 8) z ∈ (corrected (H4.Stacks433.B.canonical s)).M (d+1) := by
  let D := chernData (models s)
  let C := corrected D.terms
  let F := H (Work.T06.first l q 8)
  refine on_corrected D.terms F (fun i => (C.M (i+1)).toAddSubgroup) ?_ ?_ ?_ hz
  · intro i x hx
    change x ∈ C.M (i+3+1) at hx
    rw [show i+3+1=i+1+3 by omega] at hx
    exact C.v_mem _ hx
  · intro x
    simpa only [pow_one] using H_pow_t (Work.T06.first l q 8) 1 x
  · intro W
    have pr := H_project (properPush W.f (D.descend W) 8) _ _
      (Work.T06.projection q W ((Work.T03.projection_norm s).source W)
        (D.descend W) 8 l) (fundamental D W)
    have eq : Work.T06.send D W (Work.T06.act W [l.pull W.f] (fundamental D W)) =
        F (C.gen W) := by
      rw [← basic D W,Work.T06.act,List.map_singleton,List.prod_singleton]
      exact pr
    change F (C.gen W) ∈ C.M (Corrected.codim W + 1)
    rw [← eq]
    simpa only [List.length_singleton,Nat.cast_one] using A5.smooth_closed W [l.pull W.f]

theorem monomial_mem (i : ℕ) {x : Carrier (spaces n).Y}
    (hx : x ∈ (moduleAt n).M d) :
    (H (hOp (spaces n) 8) ^ i) (Work.T06.lift (pullB (ambient (spaces n)) 8) x) ∈
      (moduleAt (n+1)).M (d+i) := by
  induction i with
  | zero =>
    rw [pow_zero,Nat.cast_zero,add_zero]
    exact Spread.projective_pull (ambient (spaces n)) (hyper (spaces n)) (atlas (spaces n)) hx
  | succ i ih =>
    rw [pow_succ',Nat.cast_succ,← add_assoc]
    exact line_closed (spaces (n+1)).qp (hyper (spaces n)) ih

#print axioms monomial_mem


theorem monomial {a b c : ℤ} (v : PointValue d a b c) (l : List ℕ) :
    ∃ y ∈ (moduleAt l.length).M (d + l.sum),
      Records (n:=l.length) (d + l.sum) y (l.foldr place (fun _ => a))
        (l.foldr place (fun _ => b)) (l.foldr place (fun _ => c)) := by
  induction l with
  | nil =>
    obtain ⟨x,hx,e,f,g⟩ := v
    simp only [List.sum_nil,List.length_nil,List.foldr_nil,Nat.cast_zero,add_zero]
    refine ⟨x,hx,?_⟩
    rintro (_|⟨i,l⟩) h
    · simp only [List.sum_nil,Nat.cast_zero,sub_zero]
      exact ⟨⟨x,hx,e,f,g⟩,e,f,g⟩
    · have := h.1
      simp at this
  | cons i l ih =>
    obtain ⟨x,hx,h⟩ := ih
    simp only [List.sum_cons,List.length_cons,List.foldr_cons,Nat.cast_add]
    rw [show d + (i + (l.sum:ℤ)) = d + l.sum + i by omega]
    refine ⟨_,monomial_mem i hx,Records.step ?_⟩
    rw [add_sub_cancel_right]
    exact h

#print axioms monomial

end H4.Stacks433.EulerGeometry.Lines
end
