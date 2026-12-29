import ConeChart

/-! The connected grading controls factors, units and the order of a divisor. -/
namespace Kap15.Moving.Dilation
open Polynomial Submodule
open scoped Pointwise
variable {F A σ : Type} [Field F] [CommRing A] [Algebra F A]
    {x : σ → A} (D : Dilation F x)

theorem at_one (z : A) : eval 1 (D.toAlgHom z) = z := by
  have hz : z ∈ Algebra.adjoin F (Set.range x) := by rw [D.generates];trivial
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [D.coord,eval_mul,eval_C,eval_X,mul_one]
  | algebraMap r => rw [D.scalar,eval_C]
  | add _ _ _ _ h k => rw [map_add,eval_add,h,k]
  | mul _ _ _ _ h k => rw [map_mul,eval_mul,h,k]

theorem faithful : Function.Injective D.toAlgHom :=
  Function.LeftInverse.injective D.at_one

theorem recover (z : A)
    (hz : (D.toAlgHom z).natDegree ≤ (D.toAlgHom z).natTrailingDegree) :
    z ∈ layer F x (D.toAlgHom z).natDegree := by
  let p := D.toAlgHom z
  have he : p = C (p.coeff p.natDegree) * X ^ p.natDegree := by
    ext i
    rw [coeff_C_mul_X_pow]
    split
    · rename_i hi
      rw [hi]
    · rename_i hi
      rcases lt_or_gt_of_ne hi with ht|ht
      · exact coeff_eq_zero_of_lt_natTrailingDegree (ht.trans_le hz)
      · exact coeff_eq_zero_of_natDegree_lt ht
  have h := congrArg (eval 1) he
  rw [eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,show eval 1 p = z from D.at_one z] at h
  have ht := D.piece z p.natDegree
  change p.coeff p.natDegree ∈ layer F x p.natDegree at ht
  rw [←h] at ht
  exact ht

variable [IsDomain A]
include D

theorem units {z : A} (hu : IsUnit z) : ∃ t, algebraMap F A t = z := by
  have he := natDegree_eq_zero_of_isUnit (hu.map D.toAlgHom)
  have h := D.recover z (he.le.trans (Nat.zero_le _))
  rw [he,layer,pow_zero,Submodule.mem_one] at h
  exact h

theorem plus_unit {z : A} (hu : IsUnit z) (hne : z ≠ -1) : IsUnit (1+z) := by
  obtain ⟨t,rfl⟩ := D.units hu
  have hm : 1+t ≠ 0 := fun h => hne (by rw [eq_neg_of_add_eq_zero_right h,map_neg,map_one])
  simpa only [map_add,map_one] using hm.isUnit.map (algebraMap F A)

theorem factor {z w : A} {n : ℕ} (hn : z*w ≠ 0) (h : z*w ∈ layer F x n) :
    ∃ i j, i+j = n ∧ z ∈ layer F x i ∧ w ∈ layer F x j := by
  have h0 := mul_ne_zero_iff.mp hn
  have hz : D.toAlgHom z ≠ 0 := fun h => h0.1 (D.faithful (h.trans (map_zero _).symm))
  have hw : D.toAlgHom w ≠ 0 := fun h => h0.2 (D.faithful (h.trans (map_zero _).symm))
  have ht := D.homogeneous h
  rw [map_mul] at ht
  have he := congrArg natDegree ht
  rw [natDegree_mul hz hw,natDegree_C_mul_X_pow _ _ hn] at he
  have h' := congrArg natTrailingDegree ht
  rw [natTrailingDegree_mul hz hw,C_mul_X_pow_eq_monomial,natTrailingDegree_monomial hn] at h'
  have h1 := natTrailingDegree_le_natDegree (D.toAlgHom z)
  have h2 := natTrailingDegree_le_natDegree (D.toAlgHom w)
  exact ⟨_,_,he,D.recover z (by omega),D.recover w (by omega)⟩

#print axioms units
#print axioms factor
end Kap15.Moving.Dilation
