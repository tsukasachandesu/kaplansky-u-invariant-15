import H4Eq9Descent

/-! # 式 (9)　34 本の重みの三乗和。整数係数で計算する。 -/
noncomputable section
open H4.LM
namespace H4.Stacks433.Eq9
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

abbrev Pairs := {p : Fin 6 × Fin 6 // p.1 < p.2}
abbrev Directions := Unit ⊕ Pairs ⊕ (Fin 3 × Fin 6)

variable {R : Type}

def weight [Ring R] (x : Fin 6 → R) (y : Fin 3 → R) : Directions → R
  | .inl _ => 0
  | .inr (.inl ij) => x ij.val.1 + x ij.val.2
  | .inr (.inr si) => -y si.1 + x si.2

variable [CommRing R]

theorem pair_cubes (x : Fin 6 → R) :
    (∑ p : Pairs, (x p.val.1 + x p.val.2)^3) =
      2*(∑ i, x i ^ 3) + 3*(∑ i, x i)*(∑ i, x i ^ 2) := by
  let f := fun p : Fin 6 × Fin 6 => (x p.1 + x p.2)^3
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2))
    (p := fun p => p.1 < p.2) (by simp) f, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [f,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  simp (config := { decide := true }) only [ite_true,ite_false,zero_add,add_zero]
  ring

theorem cross_cubes (x : Fin 6 → R) (y : Fin 3 → R) :
    (∑ p : Fin 3 × Fin 6, (-y p.1 + x p.2)^3) =
      3*(∑ i, x i ^ 3) - 3*(∑ s, y s)*(∑ i, x i ^ 2) +
      3*(∑ s, y s ^ 2)*(∑ i, x i) - 6*(∑ s, y s ^ 3) := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  ring

/-- The two coefficient identities on the left come from the rank six and
rank fifteen projective bundles. The last one is the tangent bundle calculation. -/
theorem cube_identity (q t : ℕ → R) (x : Fin 6 → R) (y : Fin 3 → R)
    (six : ∀ b, 1 ≤ b → b ≤ 3 → powerSum b (q 6) (q 7) (q 8) = -(∑ i, (-x i)^b))
    (total : ∀ b : ℕ, 1 ≤ b → b ≤ 3 →
      (∑ i, (-x i)^b) + (∑ i, (x i)^b) + (∑ s, (-y s)^b) = 0)
    (tan : powerSum 3 (t 34) (t 35) (t 36) = -(∑ i, (weight x y i)^3)) :
    Todd.t (fun i => t (33+i)) = 8 * q 6 ^ 3 - 21 * q 6 * q 7 + 15 * q 8 := by
  have qa := six 1 (by decide) (by decide)
  have qb := six 2 (by decide) (by decide)
  have qc := six 3 (by decide) (by decide)
  have ya := total 1 (by decide) (by decide)
  have yb := total 2 (by decide) (by decide)
  have yc := total 3 (by decide) (by decide)
  norm_num [powerSum,Odd.neg_pow (by decide : Odd 3),Finset.sum_neg_distrib] at qa qb qc ya yb yc
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at tan
  simp only [weight,zero_pow (by decide : (3:ℕ) ≠ 0),Finset.sum_const_zero,zero_add,
    pair_cubes,cross_cubes] at tan
  change -powerSum 3 (t 34) (t 35) (t 36) = _
  rw [tan,neg_neg]
  rw [ya,yc,eq_neg_of_add_eq_zero_right yb,← qa,← qc,← neg_eq_iff_eq_neg.mpr qb]
  ring

#print axioms pair_cubes
#print axioms cross_cubes
#print axioms cube_identity
end H4.Stacks433.Eq9
end
