import LossDegree

/-!
# The odd primes of a pencil without a common divisor on the quadric

The condition on the symmetric products is insensitive to changing the
sign of the root. At an odd prime of the multiplier, if one of the
diagonal products is a unit, a primitive pivot vector has norm of odd
valuation. Otherwise an off-diagonal product already gives independence.
-/

namespace Kap15.Subform
variable {R : Type} [CommRing R] [IsDomain R] [WfDvdMonoid R] {n : ℕ}
variable {p b d e t : R} {a U V : Fin n → R}

def mixed (b : R) (U V : Fin n → R) (i j : Fin n) : R :=
  U i * U j + b * V i * V j

def Clean (b : R) (U V : Fin n → R) : Prop :=
  ∀ p : R, Prime p → ∃ i j, ¬ p ∣ mixed b U V i j

omit [WfDvdMonoid R] in
theorem OddAt.scale_cancel (hp : Prime p) (hd : OddAt p d)
    (he : ¬ p ∣ e) {z : R} (ht : t ≠ 0) (h : t^2 * z = e * d) : OddAt p z := by
  obtain ⟨s,w,k,hs,hw,hk,hsw⟩ := hd
  refine ⟨s*t,w,e*k,mul_ne_zero hs ht,hw,fun h => (hp.dvd_or_dvd h).elim he hk,?_⟩
  rw [mul_pow,mul_assoc,h,mul_left_comm,hsw]
  ring

theorem mixed_pivot (hp : Prime p) (hd : OddAt p (Q a V)) (hn : Q a V ≠ 0)
    (he : Q a U = b * Q a V) (ho : B a U V = 0)
    {i : Fin n} (hi : ¬ p ∣ mixed b U V i i) : ReducedPlane p a := by
  let W := fun j => U i * V j - V i * U j
  have hm : Q a W = mixed b U V i i * Q a V := by
    unfold W mixed
    rw [Qline,Bsym a V U,ho,he]
    ring
  have hw : W ≠ 0 := by
    intro hz
    have h0 : mixed b U V i i ≠ 0 := fun e => hi (e ▸ dvd_zero _)
    exact mul_ne_zero h0 hn (by rw [←hm,hz];simp [Q])
  obtain ⟨t,w,j,ht,htw,hj⟩ := primitive hp W hw
  have hw₀ : w i = 0 := by
    have h : W i = 0 := by simp [W,mul_comm]
    rw [htw] at h
    exact (mul_eq_zero.mp h).resolve_left ht
  have htq : t^2 * Q a w = mixed b U V i i * Q a V := by rw [←Qmul,←htw,hm]
  have qw := (hd.scale_cancel hp hi ht htq).dvd hp
  have aux (x : Fin n → R) (c : R) (h : B a x W = c * Q a V) :
      p ∣ B a x w := by
    have e : mixed b U V i i * B a x w = c*t*Q a w := by
      apply mul_left_cancel₀ ht
      rw [mul_left_comm,←Bmul,←htw,h]
      linear_combination -c * htq
    exact (hp.dvd_or_dvd (e.symm ▸ dvd_mul_of_dvd_right qw (c*t) :
      p ∣ mixed b U V i i * B a x w)).resolve_left hi
  by_cases hui : p ∣ U i
  · have hvi : ¬ p ∣ V i := fun h => hi (dvd_add (dvd_mul_of_dvd_left hui _)
      (dvd_mul_of_dvd_right h _))
    refine ⟨V,w,i,j,hvi,hw₀,hj,hd.dvd hp,qw,aux V (U i) ?_⟩
    unfold W
    rw [Bline,Bself,Bsym a V U,ho,mul_zero,sub_zero]
  · refine ⟨U,w,i,j,hui,hw₀,hj,by rw [he];exact dvd_mul_of_dvd_right (hd.dvd hp) _,
      qw,aux U (-(V i*b)) ?_⟩
    unfold W
    rw [Bline,Bself,ho,he]
    ring

theorem mixed_offdiag (hp : Prime p) (hd : OddAt p (Q a V))
    (he : Q a U = b * Q a V) (ho : B a U V = 0)
    {i j : Fin n} (hi : p ∣ mixed b U V i i)
    (hij : ¬ p ∣ mixed b U V i j) : ReducedPlane p a := by
  let W := fun k => U i * V k - V i * U k
  have hj : ¬ p ∣ W j := by
    intro h
    apply hij
    apply hp.dvd_of_dvd_pow (n := 2)
    have h' : mixed b U V i j ^ 2 =
        mixed b U V i i * mixed b U V j j - b * W j ^ 2 := by
      unfold mixed W
      ring
    rw [h']
    exact dvd_sub (dvd_mul_of_dvd_left hi _) (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
  have wi : W i = 0 := by simp [W,mul_comm]
  have qv := hd.dvd hp
  have qw : p ∣ Q a W := by
    unfold W
    rw [Qline,Bsym a V U,ho,mul_zero,sub_zero,he]
    exact dvd_add (dvd_mul_of_dvd_right qv _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right qv _) _)
  by_cases hui : p ∣ U i
  · have hvi : ¬ p ∣ V i := fun h => hj (dvd_sub (dvd_mul_of_dvd_left hui _)
      (dvd_mul_of_dvd_left h _))
    refine ⟨V,W,i,j,hvi,wi,hj,qv,qw,?_⟩
    unfold W
    rw [Bline,Bself,Bsym a V U,ho,mul_zero,sub_zero]
    exact dvd_mul_of_dvd_right qv _
  · refine ⟨U,W,i,j,hui,wi,hj,by rw [he];exact dvd_mul_of_dvd_right qv _,qw,?_⟩
    unfold W
    rw [Bline,Bself,ho,mul_zero,zero_sub,he]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right qv _) _)

theorem Clean.odd_plane (hc : Clean b U V) (hp : Prime p) (hd : OddAt p (Q a V))
    (hn : Q a V ≠ 0) (he : Q a U = b * Q a V) (ho : B a U V = 0) :
    ReducedPlane p a := by
  obtain ⟨i,j,hij⟩ := hc p hp
  by_cases hi : p ∣ mixed b U V i i
  · exact mixed_offdiag hp hd he ho hi hij
  · exact mixed_pivot hp hd hn he ho hi

end Kap15.Subform
