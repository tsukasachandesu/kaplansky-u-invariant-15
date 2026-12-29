import OddPrime

/-!
# Descent of a multiplier modulo a quadratic norm

Work with a single denominator. This makes it possible to transfer parity
through any descent step even if a prime divides that denominator.
-/

namespace Kap15.Subform

variable {R : Type*} [CommRing R] [IsDomain R] {p b d e f : R}

/-- The quotient e/d is a norm in the fraction field when d,e are nonzero.
All equations in this predicate remain in the integral domain. -/
def ToNorm (b d e : R) : Prop :=
  ∃ x y m : R, m ≠ 0 ∧ d * (y^2 + b*x^2) = e*m^2

theorem ToNorm.refl (b d : R) : ToNorm b d d :=
  ⟨0,1,1,one_ne_zero,by ring⟩

theorem ToNorm.trans (h : ToNorm b d e) (g : ToNorm b e f) : ToNorm b d f := by
  obtain ⟨x,y,m,hm,h⟩ := h
  obtain ⟨z,w,n,hn,g⟩ := g
  refine ⟨y*z+x*w, y*w-b*x*z, m*n, mul_ne_zero hm hn, ?_⟩
  calc
    _ = (d * (y^2+b*x^2)) * (w^2+b*z^2) := by ring
    _ = e * (w^2+b*z^2) * m^2 := by rw [h]; ring
    _ = _ := by rw [g]; ring

omit [IsDomain R] in
theorem ToNorm.remove_square {s : R} (hs : s ≠ 0) : ToNorm b (s^2*d) d :=
  ⟨0,1,s,hs,by ring⟩

omit [IsDomain R] in
theorem ToNorm.map {S : Type*} [CommRing S] (j : R →+* S) (hj : Function.Injective j)
    (h : ToNorm b d e) : ToNorm (j b) (j d) (j e) := by
  obtain ⟨x,y,m,hm,h⟩ := h
  refine ⟨j x,j y,j m,(map_ne_zero_iff _ hj).mpr hm,?_⟩
  simpa only [map_mul,map_pow,map_add] using congrArg j h

omit [IsDomain R] in
theorem ToNorm.scale (h : ToNorm b d e) (k : R) : ToNorm b (d*k) (e*k) := by
  obtain ⟨x,y,m,hm,h⟩ := h
  refine ⟨x,y,m,hm,?_⟩
  rw [mul_right_comm d k,h,mul_right_comm]

variable [WfDvdMonoid R]

theorem InertAt.norm_parity (hp : Prime p) (hi : InertAt p b) (x y : R)
    (hn : y^2 + b*x^2 ≠ 0) :
    ∃ s w : R, s ≠ 0 ∧ ¬p ∣ w ∧ y^2 + b*x^2 = s^2*w := by
  have hv : ![x,y] ≠ 0 := by
    intro h
    have hx : x = 0 := congrFun h 0
    have hy : y = 0 := congrFun h 1
    exact hn (by rw [hx,hy]; ring)
  obtain ⟨s,v,i,hs,he,hv⟩ := primitive hp ![x,y] hv
  refine ⟨s,(v 1)^2+b*(v 0)^2,hs,?_,?_⟩
  · intro h
    obtain ⟨h₀,h₁⟩ := hi (v 0) (v 1) h
    fin_cases i
    · exact hv h₀
    · exact hv h₁
  · have hx : x = s * v 0 := congrFun he 0
    have hy : y = s * v 1 := congrFun he 1
    rw [hx,hy]; ring

theorem OddAt.pullback (hp : Prime p) (hi : InertAt p b)
    (h : ToNorm b d e) (he : OddAt p e) : OddAt p d := by
  obtain ⟨x,y,m,hm,h⟩ := h
  obtain ⟨s,t,k,hs,ht,hk,he⟩ := he
  have he' : e ≠ 0 := by
    intro hz
    apply mul_ne_zero (mul_ne_zero hp.ne_zero (show k ≠ 0 from fun g => hk (g ▸ dvd_zero p)))
      (pow_ne_zero 2 ht)
    rw [← he,hz,mul_zero]
  have hn : y^2 + b*x^2 ≠ 0 := by
    intro hz
    exact mul_ne_zero he' (pow_ne_zero 2 hm) (by rw [← h, hz, mul_zero])
  obtain ⟨r,w,hr,hw,hw'⟩ := hi.norm_parity hp x y hn
  have hw₀ : w ≠ 0 := fun g => hw (g ▸ dvd_zero p)
  refine ⟨s*r*w,t*m,k*w,mul_ne_zero (mul_ne_zero hs hr) hw₀,mul_ne_zero ht hm,
    fun g => hw ((hp.dvd_or_dvd g).resolve_left hk),?_⟩
  calc
    _ = s^2 * (d * (r^2*w)) * w := by ring
    _ = s^2 * e * m^2 * w := by rw [← hw',h,mul_assoc (s^2) e]
    _ = _ := by rw [he]; ring

end Kap15.Subform
