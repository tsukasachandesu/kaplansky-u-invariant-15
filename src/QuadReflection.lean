import Weighted

/-! A rational parametrization of a quadric with a prescribed generic
point in its image. A sign change on the last coordinate ensures the
pairing used for the projection is nonzero. -/

namespace Kap15.Place
open Subform MvPolynomial
variable {E T : Type} [Field E] [Field T] [Algebra E T] [NeZero (2 : T)]
    {n : ℕ} {a v : Fin n → E} {p : Fin n → T}

theorem choose_center (hv : Q a v = 0) (j : Fin n) (hj : v j ≠ 0)
    (ha : a j ≠ 0) (hp : p j = 1) :
    ∃ u : Fin n → E, Q a u = 0 ∧
      B (fun i => algebraMap E T (a i)) (fun i => algebraMap E T (u i)) p ≠ 0 := by
  let f := algebraMap E T
  let b := fun i => f (a i)
  by_cases h : B b (fun i => f (v i)) p = 0
  · let u := fun i => if i = j then -v i else v i
    refine ⟨u,?_,?_⟩
    · rw [← hv]
      apply Finset.sum_congr rfl
      intro i _
      simp only [u]
      split <;> simp
    · have e : B b (fun i => f (u i)) p - B b (fun i => f (v i)) p =
          -(2 * f (a j) * f (v j)) := by
        unfold B
        rw [← Finset.sum_sub_distrib,Finset.sum_eq_single j]
        · simp only [u,if_true,b,hp,map_neg]
          ring
        · intro i _ hi
          simp [u,hi]
        · simp
      rw [h,sub_zero] at e
      exact e.symm ▸ neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (NeZero.ne _)
        ((map_ne_zero f).mpr ha)) ((map_ne_zero f).mpr hj))
  · exact ⟨v,hv,h⟩

theorem reflected_point (hv : Q a v = 0) (j : Fin n) (hj : v j ≠ 0)
    (ha : a j ≠ 0) (hp : p j = 1) (hq : Q (fun i => algebraMap E T (a i)) p = 0) :
    ∃ (P : Fin n → MvPolynomial (Fin n) E)
      (g : MvPolynomial (Fin n) E →ₐ[E] T),
      Q (fun i => C (a i)) P = 0 ∧ g (P j) ≠ 0 ∧ ∀ i, g (P i) = g (P j) * p i := by
  obtain ⟨u,hu,hup⟩ := choose_center hv j hj ha hp
  let f := algebraMap E T
  let b := fun i => f (a i)
  let w := fun i => f (u i)
  let z := fun i => 1 * w i - 1 * p i
  let g := aeval (R := E) z
  let A : Fin n → MvPolynomial (Fin n) E := fun i => C (a i)
  let U : Fin n → MvPolynomial (Fin n) E := fun i => C (u i)
  let P := fun i => Q A X * U i - (2 * B A U X) * X i
  have hw : Q b w = 0 := by
    rw [show Q b w = f (Q a u) from (Qmap f a u).symm,hu,map_zero]
  have hU : Q A U = 0 := by
    rw [show Q A U = C (Q a u) from (Qmap C a u).symm,hu,map_zero]
  have hP : Q A P = 0 := by
    unfold P
    rw [Qline,hU,Bsym A]
    ring
  have hr (i) : g (P i) = -(2 * B b w p) * p i := by
    have hg : g (Q A X) = Q b z := by
      simp only [Q,g,A,b,f,map_sum,map_mul,map_pow,aeval_C,aeval_X]
    have hb : g (B A U X) = B b w z := by
      simp only [B,g,A,U,b,w,f,map_sum,map_mul,aeval_C,aeval_X]
    have he (k) : g (U k) = w k := aeval_C _ _
    unfold P
    rw [map_sub,map_mul,map_mul,map_mul,map_ofNat,hg,he,hb,
      show g (X i) = z i from aeval_X _ _]
    unfold z
    rw [Qline,Bline,Bself,hw,hq]
    ring
  have h0 := hr j
  rw [hp,mul_one] at h0
  refine ⟨P,g,hP,?_,?_⟩
  · rw [h0]
    exact neg_ne_zero.mpr (mul_ne_zero (NeZero.ne _) hup)
  · intro i
    rw [h0,hr]

end Kap15.Place
