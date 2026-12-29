import Drop
import CliffordKernel

/-!
# The Clifford generators for the two Hilbert congruences

The odd-dimensional volume element takes the original generators
into the even algebra. For the even-dimensional form the fifteen
generators from the index drop produce an off-diagonal two by two
representation, with separate maps between the two components.
-/

namespace Kap15.Hilbert
open CliffordAlgebra QuadraticMap PfTenKNEvenCliffordBaseChange
variable {F D : Type} [Field F] [Ring D] [Algebra F D]

theorem odd_involution [NeZero (2 : F)] {V : Type} [AddCommGroup V] [Module F V]
    (q : QuadraticForm F V) (v : Fin 15 → V) (l : List (Fin 15)) :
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
theorem gamma_a [NeZero (2 : F)] {a : Fin 15 → F} (ha : ∀ i, a i ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ γ : Fin 15 → EvenAlg a,
      (∀ i, γ i * γ i = algebraMap F (EvenAlg a) (c * a i)) ∧
      ∀ i j, i ≠ j → γ i * γ j + γ j * γ i = 0 := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  let q := weightedSumSquares F a
  let v := fun i : Fin 15 => (Pi.single i 1 : Fin 15 → F)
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
  let l := (Finset.univ : Finset (Fin 15)).toList
  let z := (l.map g).prod
  have hn : l.Nodup := Finset.nodup_toList _
  have hl : l.length = 15 := by simp [l]
  have hz (i) : z * g i = g i * z := by
    have count : l.countP (fun j => decide (j ≠ i)) = 14 := by
      have c := hn.card_eq_countP (P := fun j => j ≠ i)
      simpa [l, Finset.filter_ne', Finset.card_erase_of_mem] using c.symm
    unfold z
    rw [Volume.move_letter g anti i l, count, show (14 : ℕ) = 2*7 by decide,pow_mul]
    simp
  have hi : involute z = -z := by
    have h := odd_involution q v l
    rw [hl,show (-1 : CliffordAlgebra q)^15 = -1 by
      simpa using (show Odd 15 by decide).neg_one_pow (α := CliffordAlgebra q),neg_one_mul] at h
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

theorem gamma_pair {b : Fin 16 → F} (hb : ∀ i, b i ≠ 0)
    (hf : Index.Frame (A := D) (Drop.weights b)) :
    ∃ c : F, c ≠ 0 ∧ ∃ P Q : Fin 16 → D,
      (∀ i, P i * Q i = algebraMap F D (c * b i)) ∧
      (∀ i, Q i * P i = algebraMap F D (c * b i)) ∧
      (∀ i j, i ≠ j → P i * Q j + P j * Q i = 0) ∧
      ∀ i j, i ≠ j → Q i * P j + Q j * P i = 0 := by
  obtain ⟨g,hg,ht⟩ := hf
  let z := Fin.castSucc (Fin.last 14)
  let c := (b z)⁻¹
  let r : Fin 15 → Fin 16 := Fin.cons (Fin.last 15) (fun i => i.castSucc.castSucc)
  let P : Fin 16 → D := Fin.snoc (Fin.snoc (fun i : Fin 14 => g i.succ) 1) (g 0)
  let Q : Fin 16 → D := Fin.snoc (Fin.snoc (fun i : Fin 14 => -g i.succ) 1) (-g 0)
  have hw (i) : g i * g i = -algebraMap F D (c * b (r i)) := by
    rw [hg]
    cases i using Fin.cases <;> simp [Drop.weights,c,z,r]
  have cases' (i : Fin 16) : (i = z ∧ P i = 1 ∧ Q i = 1) ∨
      ∃ k, i = r k ∧ P i = g k ∧ Q i = -g k := by
    cases i using Fin.lastCases with
    | last => right; exact ⟨0,by simp only [r,P,Q,Fin.cons_zero,Fin.snoc_last,and_self]⟩
    | cast i =>
      cases i using Fin.lastCases with
      | last => left; simp only [z,P,Q,Fin.snoc_castSucc,Fin.snoc_last,and_self]
      | cast j => right; exact ⟨j.succ,by simp [r,P,Q]⟩
  have hz : c*b z = 1 := inv_mul_cancel₀ (hb _)
  refine ⟨c,inv_ne_zero (hb _),P,Q,?_,?_,?_,?_⟩
  · intro i
    rcases cases' i with ⟨h,hp,hq⟩ | ⟨k,h,hp,hq⟩
    · rw [hp,hq,h,hz,map_one,one_mul]
    · rw [hp,hq,h,mul_neg,hw,neg_neg]
  · intro i
    rcases cases' i with ⟨h,hp,hq⟩ | ⟨k,h,hp,hq⟩
    · rw [hp,hq,h,hz,map_one,one_mul]
    · rw [hp,hq,h,neg_mul,hw,neg_neg]
  · intro i j hij
    rcases cases' i with ⟨hi,pi,qi⟩ | ⟨u,hi,pi,qi⟩ <;>
      rcases cases' j with ⟨hj,pj,qj⟩ | ⟨v,hj,pj,qj⟩
    · exact (hij (hi.trans hj.symm)).elim
    · rw [pi,qi,pj,qj,one_mul,mul_one,neg_add_cancel]
    · rw [pi,qi,pj,qj,one_mul,mul_one,add_neg_cancel]
    · have h : u ≠ v := fun h => hij (by rw [hi,hj,h])
      rw [pi,qi,pj,qj,mul_neg,mul_neg,ht u v h,neg_neg,add_neg_cancel]
  · intro i j hij
    rcases cases' i with ⟨hi,pi,qi⟩ | ⟨u,hi,pi,qi⟩ <;>
      rcases cases' j with ⟨hj,pj,qj⟩ | ⟨v,hj,pj,qj⟩
    · exact (hij (hi.trans hj.symm)).elim
    · rw [pi,qi,pj,qj,one_mul,mul_one,add_neg_cancel]
    · rw [pi,qi,pj,qj,one_mul,mul_one,neg_add_cancel]
    · have h : u ≠ v := fun h => hij (by rw [hi,hj,h])
      rw [pi,qi,pj,qj,neg_mul,neg_mul,ht u v h,neg_neg,add_neg_cancel]

theorem gamma_b {b : Fin 16 → F} (hb : ∀ i, b i ≠ 0)
    (hf : Index.Frame (A := D) (Drop.weights b)) :
    ∃ c : F, c ≠ 0 ∧ ∃ γ : Fin 16 → Matrix (Fin 2) (Fin 2) D,
      (∀ i, γ i * γ i = algebraMap F (Matrix (Fin 2) (Fin 2) D) (c * b i)) ∧
      ∀ i j, i ≠ j → γ i * γ j + γ j * γ i = 0 := by
  obtain ⟨c,hc,P,Q,hp,hq,hp',hq'⟩ := gamma_pair hb hf
  let γ (i) : Matrix (Fin 2) (Fin 2) D := !![0,P i; Q i,0]
  refine ⟨c,hc,γ,?_,?_⟩
  · intro i
    change γ i * γ i = Matrix.diagonal (fun _ => algebraMap F D (c*b i))
    ext r s
    fin_cases r <;> fin_cases s <;> simp [γ,Matrix.diagonal_apply,hp,hq]
  · intro i j hij
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [γ,hp' i j hij,hq' i j hij]

end Kap15.Hilbert
