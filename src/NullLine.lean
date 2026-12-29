import LossDegree

/-!
# An odd intersection of two null vectors produces a residual plane

Use the pivot of a constant vector and divide the other direction by
its common prime powers. If the pivot in the second vector is itself
zero in the residue, the two directions are already independent.
-/

namespace Kap15.Subform
variable {R : Type} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    {n : ℕ} {a u y : Fin n → R} {p : R}

theorem null_odd_plane (hp : Prime p) (h2 : ¬p ∣ 2)
    (hu : Q a u = 0) (hy : Q a y = 0) (hn : B a u y ≠ 0)
    (ho : OddAt p (B a u y)) (i : Fin n) (hi : ¬p ∣ u i)
    (hj : ∃ j, ¬p ∣ y j) : ReducedPlane p a := by
  have hd := ho.dvd hp
  by_cases hiy : p ∣ y i
  · obtain ⟨j,hj⟩ := hj
    let w := fun k => u i * y k - y i * u k
    have hwj : ¬p ∣ w j := by
      intro h
      have h' : p ∣ u i * y j :=
        (dvd_sub_left (dvd_mul_of_dvd_left hiy (u j))).mp h
      exact (hp.dvd_or_dvd h').elim hi hj
    refine ⟨u,w,i,j,hi,by simp [w,mul_comm],hwj,by rw [hu]; exact dvd_zero p,?_,?_⟩
    · unfold w
      rw [Qline,hu,hy,Bsym a y u]
      rw [mul_zero,mul_zero,add_zero,zero_sub,dvd_neg]
      exact dvd_mul_of_dvd_right hd _
    · unfold w
      rw [Bline,Bself,hu,mul_zero,sub_zero]
      exact dvd_mul_of_dvd_right hd _
  let w := fun k => u i * y k - y i * u k
  have e : B a u w = u i * B a u y := by
    unfold w
    rw [Bline,Bself,hu,mul_zero,sub_zero]
  have hw : w ≠ 0 := by
    intro hz
    have hi' : u i ≠ 0 := fun h => hi (h ▸ dvd_zero p)
    exact mul_ne_zero hi' hn (by rw [← e,hz];simp [B])
  obtain ⟨s,v,j,hs,hv,hjv⟩ := primitive hp w hw
  have hvi : v i = 0 := by
    have : w i = 0 := by simp [w,mul_comm]
    rw [hv] at this
    exact (mul_eq_zero.mp this).resolve_left hs
  have eq : s^2 * Q a v = 2 * u i * y i * (- B a u y) := by
    rw [← Qmul,← hv]
    unfold w
    rw [Qline,hy,hu,Bsym a y u]
    ring
  have odd : OddAt p (Q a v) := by
    obtain ⟨l,t,k,hl,ht,hk,hk'⟩ := ho
    have hmk : ¬p ∣ -(2*u i*y i*k) := by
      rw [dvd_neg]
      intro h
      exact (hp.dvd_or_dvd ((hp.dvd_or_dvd ((hp.dvd_or_dvd h).resolve_right hk)).resolve_right
        hiy)).elim h2 hi
    refine ⟨l*s,t,-(2*u i*y i*k),mul_ne_zero hl hs,ht,hmk,?_⟩
    rw [mul_pow,mul_assoc,eq]
    linear_combination -(2*u i*y i)*hk'
  have pv := odd.dvd hp
  have ep : s * Q a v = -(2 * y i * B a u v) := by
    apply mul_left_cancel₀ hs
    rw [← mul_assoc,← pow_two,eq]
    rw [hv,Bmul] at e
    linear_combination 2 * y i * e
  have hb : p ∣ B a u v := by
    have h := dvd_mul_of_dvd_right pv s
    rw [ep,dvd_neg] at h
    exact (hp.dvd_or_dvd h).resolve_left fun h' => (hp.dvd_or_dvd h').elim h2 hiy
  exact ⟨u,v,i,j,hi,hvi,hjv,by rw [hu]; exact dvd_zero p,pv,hb⟩

end Kap15.Subform
