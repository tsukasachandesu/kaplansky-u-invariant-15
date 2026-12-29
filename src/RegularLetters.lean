import Gamma
import StableGamma
import Extension

/-! Volume generators and their right regular actions. -/
noncomputable section
namespace Kap15.Hilbert
open CliffordAlgebra QuadraticMap PfTenKNEvenCliffordBaseChange Module
variable {F D A : Type} [Field F] [Ring D] [Algebra F D] [Ring A] [Algebra F A]
  {m n : ℕ} {a : Fin n → F} {u : Fin n → D}

def Letters (a : Fin n → F) (u : Fin n → D) : Prop :=
  (∀ i, a i ≠ 0) ∧ ∃ c : F, c ≠ 0 ∧
  (∀ i, u i * u i = algebraMap F D (c * a i)) ∧
  ∀ i j, i ≠ j → u i * u j + u j * u i = 0

theorem Letters.map (h : Letters a u) (e : D →ₐ[F] A) : Letters a (fun i => e (u i)) := by
  obtain ⟨ha,c,hc,hs,ht⟩ := h
  refine ⟨ha,c,hc,fun i => ?_,fun i j hij => ?_⟩
  · rw [← map_mul, hs, e.commutes]
  · rw [← map_mul,← map_mul,←map_add,ht i j hij,map_zero]

theorem Letters.right (h : Letters a u) :
    IsGamma a (fun i => LinearMap.mulRight F (u i)) := by
  obtain ⟨ha,c,hc,hs,ht⟩ := h
  refine ⟨ha,c,hc,fun i => ?_,fun i j hij => ?_⟩
  · ext r
    change r * u i * u i = (c*a i) • r
    rw [mul_assoc,hs,← Algebra.commutes,Algebra.smul_def]
  · ext r
    change r * u j * u i + r * u i * u j = 0
    rw [mul_assoc,mul_assoc,←mul_add,ht j i hij.symm,mul_zero]

theorem right_commuting {v w : D} (he : v * w = w * v) :
    LinearMap.mulRight F v * LinearMap.mulRight F w =
      LinearMap.mulRight F w * LinearMap.mulRight F v := by
  ext t
  change t * w * v = t * v * w
  rw [mul_assoc,mul_assoc,he]

theorem odd_involution_any [NeZero (2 : F)] {V : Type} [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (v : Fin (2*m+1) → V) (l : List (Fin (2*m+1))) :
    involute (l.map (fun i => ι q (v i))).prod =
      (-1 : CliffordAlgebra q)^l.length * (l.map (fun i => ι q (v i))).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,map_mul,involute_ι,ih,List.length_cons,pow_succ]
    have h : Commute (ι q (v i)) ((-1 : CliffordAlgebra q)^l.length) :=
      (Commute.one_right _).neg_right.pow_right _
    rw [neg_mul,← mul_assoc,h.eq,mul_neg_one,neg_mul,mul_assoc]

set_option maxHeartbeats 700000 in
theorem odd_letters [NeZero (2 : F)] {a : Fin (2*m+1) → F} (ha : ∀ i, a i ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ γ : Fin (2*m+1) → OddEven (n:=m) a,
      (∀ i, γ i * γ i = algebraMap F (OddEven (n:=m) a) (c * a i)) ∧
      ∀ i j, i ≠ j → γ i * γ j + γ j * γ i = 0 := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  let q := weightedSumSquares F a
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
  let γ (i) : even q := ⟨z*g i,(mem_even_iff_involute_eq _ _).mpr (by
    rw [map_mul,hi,show involute (g i) = -g i from involute_ι _,neg_mul_neg])⟩
  have prod (i j) : ((γ i * γ j : even q) : CliffordAlgebra q) =
      z*z*(g i * g j) := by
    change z * g i * (z * g j) = _
    rw [mul_assoc,← mul_assoc (g i),← hz, mul_assoc,mul_assoc]
  refine ⟨c,hc,γ,?_,?_⟩
  · intro i
    apply Subtype.ext
    change ((γ i * γ i : even q) : CliffordAlgebra q) = algebraMap F (CliffordAlgebra q) (c*a i)
    rw [prod,hz₂,hsq,← map_mul]
  · intro i j hij
    apply Subtype.ext
    change ((γ i * γ j : even q) : CliffordAlgebra q) + ((γ j * γ i : even q) : CliffordAlgebra q) = 0
    rw [prod,prod,anti i j hij,mul_neg,neg_add_cancel]


theorem letters_odd [NeZero (2 : F)] {a : Fin (2*m+1) → F} (ha : ∀ i, a i ≠ 0) :
    ∃ u : Fin (2*m+1) → OddEven a, Letters a u := by
  obtain ⟨c,hc,u,hs,ht⟩ := odd_letters ha
  exact ⟨u,ha,c,hc,hs,ht⟩
#print axioms letters_odd
end Kap15.Hilbert
end
