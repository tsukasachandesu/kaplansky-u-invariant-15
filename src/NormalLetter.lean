import OddFamilyAction

/-! The volume element turns a vector normal to an isotropic family
into a right action on the common annihilator. -/
noncomputable section
namespace Kap15.Hilbert.OddSection
open CliffordAlgebra QuadraticMap PfTenKNEvenCliffordBaseChange Module
open CliffordKernel
variable {F : Type} [Field F] [NeZero (2:F)] {m : ℕ}

def scale (a : Fin (2*m+1) → F) : F :=
  (-1 : F)^((2*m+1).choose 2) * ∏ i, a i

set_option maxHeartbeats 1100000 in
theorem central_odd {a : Fin (2*m+1) → F} (ha : ∀ i, a i ≠ 0) :
    let q := weightedSumSquares F a
    ∃ z : CliffordAlgebra q, involute z = -z ∧ z*z = algebraMap F _ (scale a) ∧
      ∀ x, z * ι q x = ι q x * z := by
  intro q
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  let v := fun i : Fin (2*m+1) => (Pi.single i 1 : Fin (2*m+1) → F)
  let g := fun i => ι q (v i)
  have hsq (i) : g i * g i = algebraMap F (CliffordAlgebra q) (a i) := by
    unfold g
    rw [ι_sq_scalar]
    simp [q,v,weightedSumSquares_apply,Pi.single_apply]
  have anti (i j) (hij : i ≠ j) : g i * g j = -(g j * g i) := by
    apply eq_neg_of_add_eq_zero_left
    unfold g
    rw [ι_mul_ι_add_swap]
    have h : polar q (v i) (v j) = 0 := by
      simp only [q,polar,weightedSumSquares_apply,smul_eq_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro k _
      by_cases h : k = i
      · subst k; simp [v,Pi.single_eq_of_ne hij]
      · simp [v,Pi.single_eq_of_ne h]
    rw [h,map_zero]
  let l := (Finset.univ : Finset (Fin (2*m+1))).toList
  let z := (l.map g).prod
  have hn : l.Nodup := Finset.nodup_toList _
  have hl : l.length = 2*m+1 := by simp [l]
  have hz (i) : z * g i = g i * z := by
    have count : l.countP (fun j => decide (j ≠ i)) = 2*m := by
      have c := hn.card_eq_countP (P := fun j => j ≠ i)
      simpa [l, Finset.filter_ne', Finset.card_erase_of_mem] using c.symm
    unfold z
    rw [Volume.move_letter g anti i l, count,pow_mul]
    simp
  have hi : involute z = -z := by
    have h := odd_involution_any q v l
    rw [hl,show (-1 : CliffordAlgebra q)^(2*m+1) = -1 by
      simpa using (show Odd (2*m+1) from ⟨m,rfl⟩).neg_one_pow (α := CliffordAlgebra q),neg_one_mul] at h
    exact h
  let c := (-1 : F)^(l.length.choose 2) * (l.map a).prod
  have hc : c ≠ 0 := by
    unfold c
    rw [← List.prod_toFinset a hn]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun i _ => ha i)
  have hz₂ : z*z = algebraMap F _ c := Volume.volume_sq g a hsq anti l hn
  refine ⟨z,hi,?_,?_⟩
  · rw [hz₂]
    have he : c = scale a := by
      unfold c scale
      rw [←List.prod_toFinset a hn,hl]
      simp [l]
    rw [he]
  intro x
  have hx : x = ∑ i, (x i) • (v i) := by
    conv => lhs; rw [←Finset.univ_sum_single x]
    apply Finset.sum_congr rfl
    intro i _
    ext j
    by_cases h : j = i
    · subst j; simp [v]
    simp [v,Pi.single_eq_of_ne h]
  rw [hx,map_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,hz i]

theorem normal_letter {a : Fin (2*m+1) → F} (ha : ∀ i, a i ≠ 0)
    (w : Fin (2*m+1) → F) :
    let q := weightedSumSquares F a
    ∃ d : CliffordAlgebra.even q,
      d*d = algebraMap F _ (scale a * q w) ∧
      ∀ x, polar q x w = 0 → (d : CliffordAlgebra q) * ι q x = -(ι q x * d) := by
  intro q
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨z,hi,hz,hc⟩ := central_odd ha
  let d : even q := ⟨z * ι q w, (mem_even_iff_involute_eq q _).mpr (by
    rw [map_mul,hi,involute_ι,neg_mul_neg])⟩
  refine ⟨d,?_,?_⟩
  · apply Subtype.ext
    change z * ι q w * (z * ι q w) = algebraMap F (CliffordAlgebra q) _
    rw [mul_assoc,←mul_assoc (ι q w),←hc w,mul_assoc,←mul_assoc,hz,ι_sq_scalar,←map_mul]
  intro x hx
  have h : ι q w * ι q x = -(ι q x * ι q w) := by
    apply eq_neg_of_add_eq_zero_left
    rw [ι_mul_ι_add_swap,polar_comm,hx,map_zero]
  change z * ι q w * ι q x = -(ι q x * (z * ι q w))
  rw [mul_assoc,h,mul_neg,←mul_assoc,hc, mul_assoc]

end Kap15.Hilbert.OddSection
end
#print axioms Kap15.Hilbert.OddSection.normal_letter
