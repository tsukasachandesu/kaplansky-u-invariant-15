import H4Eq9Frames

/-! # 式 (9)　34 切断の重みと整数 Chow 群への作用 -/
noncomputable section
open AlgebraicGeometry CategoryTheory Topology Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Frame H4.LM
open H4.Work.T06 H4.Work.T10.Family H4.Stacks433.EulerGeometry H4.Stacks433.A3
open H4.Stacks433.Two.Ground H4.Stacks433.Eq9Dir
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
open H4.Work.T09 H4.Work.T10 H4.Work.T17 Stacks.Chow H4.Generic.Cycles.Product
attribute [local instance] noethStage stageIntegral
variable {F : Type} [Field F] [CharZero F] {f : K₀ →+* F} {S : Place (proj f)}

theorem unit_zero (S : Place (proj f)) : first (unitLine S.X) S.qp 0 = 0 := by
  apply ext_prime
  intro x
  rw [Work.T06.first,Work.T04.first_prime,AddMonoidHom.zero_apply]
  have e : (frames (unitLine S.X)).frameCycle x = 0 := by
    ext y
    rw [Finsupp.zero_apply]
    by_cases h : y ⋖ x
    · rw [H4.Generic.Cycles.Frames.frameAt _ h]
      apply ordAt_zero h _ 1 isUnit_one
      rw [ratio,map_one]
      simp [unitLine]
    exact H4.Generic.Cycles.Frames.frameAway _ h
  rw [H4.Generic.Cycles.Frames.firstPrime,e,QuotientAddGroup.mk_zero]

namespace Adapted
variable (P : Adapted S)
abbrev rest (s : Fin 3) := P.G.L (.inr s)

theorem total (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 3) :
    (∑ i, (-first (P.left.L i) S.qp 0)^b) + (∑ i, first (P.left.L i) S.qp 0 ^ b) +
      (∑ i, (-first (P.rest i) S.qp 0)^b) = 0 := by
  have h := total_test P.G (by simp [All]) b lo hi
  have he := P.neg
  unfold rhs at he
  simp only [All,Fintype.sum_sum_type,he,first_dual,neg_neg (G := AddMonoid.End (CH S.X 0))] at h
  exact h

theorem weights (i : Directions) : first (lines P.frame i) S.qp 0 =
    Eq9.weight (fun j => first (P.left.L j) S.qp 0) (fun s => first (P.rest s) S.qp 0) i := by
  rcases i with i|p|q
  · exact unit_zero S
  · rw [lines,first_tensor]; rfl
  · change first ((dual (P.rest q.1)).tensor (P.left.L q.2)) S.qp 0 = _
    rw [first_tensor,first_dual]; rfl

variable (A : Projectivization (proj f) (proj f) (𝟙 (model f)))
    (dim : (Order.height (genericPoint (model f))).toNat = 33)
    (w : Witness (A := Two.Ground.bundle f) (D := A.space) (hyperplane f) A.hyperplane S)

include dim in
theorem tangent :
    powerSum 3 (w.tangent.op A.hyperplane 34) (w.tangent.op A.hyperplane 35)
      (w.tangent.op A.hyperplane 36) = -(∑ i : Directions,
        Eq9.weight (fun j => first (P.left.L j) S.qp 0) (fun s => first (P.rest s) S.qp 0) i ^ 3) := by
  let a := w.tangent
  have c := (Cotangent.covered (proj f)).charts A
  rw [dim] at c
  simp_rw [← P.weights]
  exact read_sections a.space (A.hyperplane.pull a.top) (lines P.frame)
    (c.base_change_line S.t a.sq) index_card (values P.frame A a.top a.space.f)
    (values_isSection P.frame A a.top a.space.f a.sq.w)
    (values_unit P.frame A a.top a.space.f a.sq.w) 3 (by decide) le_rfl

include dim w in
theorem impossible : False := by
  obtain ⟨T,z,⟨R⟩⟩ := adapted w
  exact exclude z R.left.L R.rest (six_test z R.left R.mem) R.total (R.tangent A dim z)

end Adapted

theorem cubic (A : Projectivization (proj f) (proj f) (𝟙 (model f)))
    (dim : (Order.height (genericPoint (model f))).toNat = 33) :
    Todd.t (segAt 0 A) = target (momAt 0 (Two.Ground.bundle f) (hyperplane f)) := by
  unfold segAt
  rw [dim]
  exact descend (model_qp f) (fun _ w => Adapted.impossible A dim w)

#print axioms unit_zero
#print axioms Adapted.total
#print axioms Adapted.weights
#print axioms Adapted.tangent
#print axioms Adapted.impossible
#print axioms cubic
end H4.Stacks433.Eq9
end
