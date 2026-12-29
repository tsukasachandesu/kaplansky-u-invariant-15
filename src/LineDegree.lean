import WeightPath
import Weighted

/-!
# Restriction to an affine line with independent direction

Even when the base point depends on the direction, the leading term
does not depend on the base point. We use this to compute the degree
of any polynomial norm after restriction.
-/

namespace Kap15.Line
open Polynomial Subform
variable {F L σ : Type} [Field F] [Field L] [Algebra F L]

noncomputable def lin (x d : L) := C d * X + C x

noncomputable def restrict (F : Type) [Field F] [Algebra F L] (x d : σ → L) :
    MvPolynomial σ F →+* L[X] :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap F L)) (fun i => lin (x i) (d i))

theorem restrict_C (x d : σ → L) (r : F) :
    restrict F x d (MvPolynomial.C r) = C (algebraMap F L r) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem restrict_X (F : Type) [Field F] [Algebra F L] (x d : σ → L) (i : σ) :
    restrict F x d (MvPolynomial.X i) = lin (x i) (d i) :=
  by rw [restrict,MvPolynomial.eval₂Hom_X']

theorem lin_ne {d : L} (hd : d ≠ 0) (x : L) : lin x d ≠ 0 := by
  intro h
  have he : (lin x d).natDegree = 1 := natDegree_linear hd
  simp [h] at he

theorem coeff_monomial (x d : σ → L) (hd : ∀ i, d i ≠ 0) (s : σ →₀ ℕ) {a : F}
    (ha : a ≠ 0) (n : ℕ) (hn : Finsupp.weight (fun _ => 1 : σ → ℕ) s ≤ n) :
    (restrict F x d (MvPolynomial.monomial s a)).coeff n =
      if Finsupp.weight (fun _ => 1 : σ → ℕ) s = n then
        MvPolynomial.aeval d (MvPolynomial.monomial s a) else 0 := by
  let r := restrict F x d (MvPolynomial.monomial s a)
  have he : r = C (algebraMap F L a) * ∏ i ∈ s.support, lin (x i) (d i) ^ s i := by
    simp only [r,MvPolynomial.monomial_eq,map_mul,restrict_C,Finsupp.prod,map_prod,map_pow,restrict_X]
  have hp (i) (_ : i ∈ s.support) : lin (x i) (d i) ^ s i ≠ 0 := pow_ne_zero _ (lin_ne (hd _) _)
  have hdeg : r.natDegree = Finsupp.weight (fun _ => 1 : σ → ℕ) s := by
    rw [he,natDegree_mul (C_ne_zero.mpr ((_root_.map_ne_zero (algebraMap F L)).mpr ha)) (Finset.prod_ne_zero_iff.mpr hp),
      natDegree_C,zero_add,natDegree_prod _ _ hp,Finsupp.weight_apply,Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [natDegree_pow,lin,natDegree_linear (hd i),smul_eq_mul]
  split
  · rename_i ht
    change r.coeff n = _
    rw [← ht,← hdeg,← leadingCoeff,he,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_prod,
      MvPolynomial.monomial_eq,map_mul,MvPolynomial.aeval_C,Finsupp.prod,map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      rw [leadingCoeff_pow,lin,leadingCoeff_linear (hd i),map_pow,MvPolynomial.aeval_X]
  · rename_i ht
    exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (lt_of_le_of_ne hn ht))

theorem restrict_top (x d : σ → L) (hd : AlgebraicIndependent F d)
    {p : MvPolynomial σ F} (hp : p ≠ 0) :
    (restrict F x d p).coeff p.totalDegree ≠ 0 := by
  classical
  let w : σ → ℕ := fun _ => 1
  let n := p.weightedTotalDegree w
  obtain ⟨s,hs,he⟩ := Finset.exists_mem_eq_sup p.support
    (MvPolynomial.support_nonempty.mpr hp) (Finsupp.weight w)
  have hz : MvPolynomial.weightedHomogeneousComponent w n p ≠ 0 := by
    intro h
    have hf := congrArg (MvPolynomial.coeff s) h
    rw [MvPolynomial.coeff_weightedHomogeneousComponent,if_pos (show Finsupp.weight w s = n from he.symm),MvPolynomial.coeff_zero] at hf
    exact (MvPolynomial.mem_support_iff.mp hs) hf
  have hi : ∀ i, d i ≠ 0 := by
    intro i h
    exact MvPolynomial.X_ne_zero i (hd (by rw [MvPolynomial.aeval_X,h,map_zero]))
  have hc : (restrict F x d p).coeff n = MvPolynomial.aeval d
      (MvPolynomial.weightedHomogeneousComponent w n p) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum,finsetSum_coeff,MvPolynomial.weightedHomogeneousComponent_apply,
      map_sum,Finset.sum_filter]
    exact Finset.sum_congr rfl fun t ht => coeff_monomial x d hi t
      (MvPolynomial.mem_support_iff.mp ht) n (MvPolynomial.le_weightedTotalDegree w ht)
  rw [←Translate.weight_total,hc]
  exact fun h => hz (hd (h.trans (map_zero _).symm))

theorem restrict_le (x d : σ → L) (p : MvPolynomial σ F) :
    (restrict F x d p).natDegree ≤ p.totalDegree := by
  change (MvPolynomial.eval₂ (C.comp (algebraMap F L))
    (fun i => lin (x i) (d i)) p).natDegree ≤ _
  rw [MvPolynomial.eval₂_eq,← Translate.weight_total]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  refine natDegree_mul_le.trans ?_
  rw [RingHom.comp_apply,natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans (le_trans ?_ (MvPolynomial.le_weightedTotalDegree _ hs))
  rw [Finsupp.weight_apply,Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul]
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ natDegree_linear_le)

theorem degree_restrict (x d : σ → L) (hd : AlgebraicIndependent F d) (p : MvPolynomial σ F) :
    (restrict F x d p).natDegree = p.totalDegree := by
  by_cases hp : p = 0
  · simp [hp]
  exact le_antisymm (restrict_le x d p) (le_natDegree_of_ne_zero (restrict_top x d hd hp))

theorem restrict_inj (x d : σ → L) (hd : AlgebraicIndependent F d) :
    Function.Injective (restrict F x d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra h
  exact restrict_top x d hd h (by rw [hp,coeff_zero])

end Kap15.Line
