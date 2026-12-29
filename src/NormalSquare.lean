import NormalLetter
import HalfRank

/-! The additional right operator has nonsquare scalar square over
the ground field when the original even algebra is division. -/
noncomputable section
namespace Kap15.Hilbert.OddSection
open CliffordAlgebra QuadraticMap Module
variable {F : Type} [Field F] [NeZero (2:F)] {m : ℕ}

set_option maxHeartbeats 800000 in
theorem normal_nonsquare (hm : 0 < m)
    {a : Fin (2*m+1) → F} (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (OddEven a))
    {w : Fin (2*m+1) → F} (hw : w ≠ 0) :
    ¬IsSquare (scale a * weightedSumSquares F a w) := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  let q := weightedSumSquares F a
  have hq (x : Fin (2*m+1) → F) (h : x ≠ 0) : q x ≠ 0 := by
    intro hx
    apply h
    apply anisotropic_of_even_domain a ha hd
    simpa only [q,weightedSumSquares_apply,smul_eq_mul,pow_two] using hx
  have hs : scale a ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun i _ => ha i)
  rintro ⟨t,ht⟩
  have h₀ : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hs (hq w hw) (ht.trans (zero_mul _))
  obtain ⟨d,h₂,h₁⟩ := normal_letter ha w
  let c := algebraMap F (even q) t
  have hc : d*c = c*d := (Algebra.commutes t d).symm
  have hdc : (d-c)*(d+c) = 0 := by
    rw [sub_mul,mul_add,mul_add,hc,h₂,ht,map_mul]
    change c*c + c*d - (c*d + c*c) = 0
    abel
  obtain ⟨s,hs₀,he⟩ : ∃ s : F, s ≠ 0 ∧ d = algebraMap F (even q) s := by
    rcases hd.eq_zero_or_eq_zero_of_mul_eq_zero hdc with h|h
    · exact ⟨t,h₀,sub_eq_zero.mp h⟩
    exact ⟨-t,neg_ne_zero.mpr h₀,by rw [map_neg];exact eq_neg_of_add_eq_zero_left h⟩
  let p := q.polarBilin w
  have hk : LinearMap.ker p ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_pi,Module.finrank_self,Fintype.card_fin]
    omega)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hpol : polar q x w = 0 := by
    rw [polar_comm]
    exact LinearMap.mem_ker.mp hx
  have heq := h₁ x hpol
  rw [he] at heq
  change algebraMap F (CliffordAlgebra q) s * ι q x = -(ι q x * algebraMap F _ s) at heq
  rw [←Algebra.commutes,←Algebra.smul_def,←neg_smul] at heq
  have hz : (2*s) • ι q x = 0 := by
    rw [two_mul s,add_smul]
    exact eq_neg_iff_add_eq_zero.mp (by rw [←neg_smul];exact heq)
  have hi : ι q x = 0 := (smul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero hs₀)
  apply hq x hne
  apply (algebraMap F (CliffordAlgebra q)).injective
  rw [←ι_sq_scalar,hi,zero_mul,map_zero]

end Kap15.Hilbert.OddSection
end
#print axioms Kap15.Hilbert.OddSection.normal_nonsquare
