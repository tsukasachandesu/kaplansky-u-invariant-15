import H4Eq9Cubes

/-! # 式 (9)　可換な作用素だけで三乗和を比較する -/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles
open H4.LM H4.Work.T06 H4.Stacks433.EulerGeometry
open scoped IsMulCommutative
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

section
variable {R : Type} [Ring R] (s : Subring R)

theorem coe_powerSum (b : ℕ) (a v w : s) :
    (powerSum b a v w : s).val = powerSum b a.val v.val w.val := by
  unfold powerSum; split_ifs <;> rfl

theorem coe_weight (x : Fin 6 → s) (y : Fin 3 → s) (i : Directions) :
    (weight x y i).val = weight (fun j => (x j).val) (fun j => (y j).val) i := by
  rcases i with _ | _ | _ <;> rfl

theorem coe_cube (q t : ℕ → s)
    (h : Todd.t (fun i => t (33+i)) = 8 * q 6 ^ 3 - 21 * q 6 * q 7 + 15 * q 8) :
    Todd.t (fun i => (t (33+i)).val) = 8 * (q 6).val ^ 3 - 21 * (q 6).val * (q 7).val + 15 * (q 8).val := by
  exact congrArg Subtype.val h
end

variable {k : Type} [Field k] [CharZero k] {V : Scheme.{0}} {p : V ⟶ Spec (.of k)}
    {A D : Source p} {L : Line A.Y} {H : Line D.Y} {S : Place p}
    (w : Witness L H S)

local notation "Q" => w.six.op L
local notation "T" => w.tangent.op H
local notation "c" => fun M => first M S.qp 0

def ops : Subring (AddMonoid.End (CH S.X 0)) :=
  Subring.closure (Set.range c ∪ (Set.range Q ∪ Set.range T))

theorem ops_comm : IsMulCommutative (ops w) := by
  apply Subring.isMulCommutative_closure
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩) _ (⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩)
  · exact (first_commute S.qp 0 i j).eq
  · exact (moment_line_at 0 w.six.space _ S.qp i j).eq
  · exact (moment_line_at 0 w.tangent.space _ S.qp i j).eq
  · exact (moment_line_at 0 w.six.space _ S.qp j i).symm.eq
  · exact (moments_commute 0 w.six.space w.six.space _ _ i j).eq
  · exact (moments_commute 0 w.six.space w.tangent.space _ _ i j).eq
  · exact (moment_line_at 0 w.tangent.space _ S.qp j i).symm.eq
  · exact (moments_commute 0 w.tangent.space w.six.space _ _ i j).eq
  · exact (moments_commute 0 w.tangent.space w.tangent.space _ _ i j).eq

theorem exclude (X : Fin 6 → Line S.X) (Y : Fin 3 → Line S.X)
    (six : ∀ b, 1 ≤ b → b ≤ 3 → powerSum b (Q 6) (Q 7) (Q 8) = -(∑ i, (-first (X i) S.qp 0)^b))
    (total : ∀ b : ℕ, 1 ≤ b → b ≤ 3 →
      (∑ i, (-first (X i) S.qp 0)^b) + (∑ i, (first (X i) S.qp 0)^b) +
      (∑ j, (-first (Y j) S.qp 0)^b) = 0)
    (tan : powerSum 3 (T 34) (T 35) (T 36) =
      -(∑ i, (weight (fun j => first (X j) S.qp 0) (fun j => first (Y j) S.qp 0) i)^3)) :
    False := by
  have coes {J : Type} [Fintype J] (f : J → ops w) :
      (∑ i, f i).val = ∑ i, (f i).val := map_sum (ops w).subtype _ _
  have := ops_comm w
  let q : ℕ → ops w := fun i => ⟨Q i,Subring.subset_closure (Or.inr (Or.inl ⟨i,rfl⟩))⟩
  let t : ℕ → ops w := fun i => ⟨T i,Subring.subset_closure (Or.inr (Or.inr ⟨i,rfl⟩))⟩
  let l : Line S.X → ops w := fun M => ⟨first M S.qp 0,Subring.subset_closure (Or.inl ⟨M,rfl⟩)⟩
  have e : actual T = target Q := by
    suffices h : Todd.t (fun i => t (33+i)) = 8 * q 6 ^ 3 - 21 * q 6 * q 7 + 15 * q 8 by
      exact coe_cube (ops w) q t h
    apply cube_identity q t (l ∘ X) (l ∘ Y)
    · intro b lo hi
      apply Subtype.ext
      simp only [coe_powerSum,Subring.coe_neg,coes,Subring.coe_pow]
      exact six b lo hi
    · intro b lo hi
      apply Subtype.ext
      simp only [Subring.coe_add,Subring.coe_neg,coes,Subring.coe_pow,Subring.coe_zero]
      exact total b lo hi
    · apply Subtype.ext
      simp only [coe_powerSum,Subring.coe_neg,coes,Subring.coe_pow,coe_weight]
      exact tan
  apply w.ne
  rw [e,sub_self]
  rfl

#print axioms coe_powerSum
#print axioms coe_weight
#print axioms coe_cube
#print axioms ops_comm
#print axioms exclude
end H4.Stacks433.Eq9
end
