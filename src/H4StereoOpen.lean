import H4StereoPoint

/-!
# 有理点からの射影

t ≠ 0 上で zᵢ = yᵢ/t とすると t (r + ∑ bᵢ zᵢ²) = -2r。
逆射はこの式で t を復元して yᵢ = t zᵢ と置く。
-/
noncomputable section
open MvPolynomial IsLocalization.Away
namespace Kap15.H4Coordinates.Cuts.Pencil.Stereo
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {F R : Type} [Field F] [CommRing R] [Algebra F R] {n : ℕ}
  (r : F) (b : Fin n → F)

theorem parameter (s : R) (v : Fin n → R) :
    eqnAt r b s (fun i => s * v i) =
      s * (s * aeval v (quad r b) - algebraMap F R (-2 * r)) := by
  simp only [eqnAt,quad,map_add,map_mul,map_neg,map_ofNat,map_sum,map_pow,aeval_C,aeval_X,
    mul_pow,show (fun i => algebraMap F R (b i) * (s ^ 2 * v i ^ 2)) =
      (fun i => s ^ 2 * (algebraMap F R (b i) * v i ^ 2)) by funext i; ring,
    ← Finset.mul_sum]
  ring

abbrev U := Localization.Away (t r b)
abbrev V := Localization.Away (quad r b)
abbrev j := Algebra.algHom F (Sphere r b) (U r b)
abbrev k := Algebra.algHom F (MvPolynomial (Fin n) F) (V r b)
def z (i : Fin n) : U r b := invSelf (t r b) * j r b (y r b i)
def s : V r b := algebraMap F _ (-2 * r) * invSelf (quad r b)

theorem t_unit : IsUnit (j r b (t r b)) := algebraMap_isUnit (t r b)
theorem d_unit : IsUnit (k r b (quad r b)) := algebraMap_isUnit (quad r b)

theorem tz (i : Fin n) : j r b (t r b) * z r b i = j r b (y r b i) := by
  rw [z,← mul_assoc,show j r b (t r b) * invSelf (t r b) = 1 from mul_invSelf _,one_mul]

theorem sd : s r b * k r b (quad r b) = algebraMap F _ (-2 * r) := by
  rw [s,mul_assoc,mul_comm (invSelf (quad r b)),
    show k r b (quad r b) * invSelf (quad r b) = 1 from mul_invSelf _,mul_one]

theorem direction (p : Sphere r b →ₐ[F] R) (v : Fin n → R) (h : IsUnit (p (t r b)))
    (hv : ∀ i, p (t r b) * v i = p (y r b i)) :
    p (t r b) * aeval v (quad r b) = algebraMap F R (-2 * r) := by
  have e : eqnAt r b (p (t r b)) (fun i => p (t r b) * v i) = 0 := by
    simpa only [eqnAt,hv,map_add,map_sub,map_pow,map_one,map_mul,map_sum,AlgHom.commutes,
      map_zero] using congrArg p (relation r b)
  rw [parameter] at e
  exact sub_eq_zero.mp (h.mul_left_cancel (e.trans (mul_zero _).symm))

theorem td : j r b (t r b) * aeval (z r b) (quad r b) = algebraMap F _ (-2 * r) :=
  direction r b (j r b) (z r b) (t_unit r b) (tz r b)

theorem both_units [CharZero F] (hr : r ≠ 0) :
    IsUnit (aeval (z r b) (quad r b)) ∧ IsUnit (s r b) := by
  have h : IsUnit (-2 * r) := (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hr).isUnit
  exact ⟨isUnit_of_mul_isUnit_right (x := j r b (t r b)) (by rw [td]; exact h.map _),
    isUnit_of_mul_isUnit_left (y := k r b (quad r b)) (by rw [sd]; exact h.map _)⟩

def toPlane : Sphere r b →ₐ[F] V r b :=
  point r b (s r b) (fun i => s r b * k r b (X i)) (by
    rw [parameter]
    have h : aeval (fun i => k r b (X i)) = k r b := MvPolynomial.algHom_ext (by
      intro i; rw [aeval_X])
    rw [h,sd,sub_self,mul_zero])

def stereoEquiv [CharZero F] (hr : r ≠ 0) : U r b ≃ₐ[F] V r b := by
  have hs : IsUnit (toPlane r b (t r b)) := by
    rw [toPlane,point_t]
    exact (both_units r b hr).2
  let g : U r b →ₐ[F] V r b := liftAlgHom (t r b) hs
  let f : V r b →ₐ[F] U r b := liftAlgHom (quad r b) (both_units r b hr).1
  have gf (a) : g (j r b a) = toPlane r b a := IsLocalization.Away.lift_eq _ hs a
  have ff (a) : f (k r b a) = aeval (z r b) a :=
    IsLocalization.Away.lift_eq _ (both_units r b hr).1 a
  have gt : g (j r b (t r b)) = s r b := by rw [gf,toPlane,point_t]
  have gy (i) : g (j r b (y r b i)) = s r b * k r b (X i) := by rw [gf,toPlane,point_y]
  have fx (i) : f (k r b (X i)) = z r b i := by rw [ff,aeval_X]
  have fs : f (s r b) = j r b (t r b) := by
    apply (both_units r b hr).1.mul_right_cancel
    rw [td,← ff,← map_mul,sd,AlgHom.commutes]
  refine AlgEquiv.ofAlgHom g f ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers (quad r b))
    apply MvPolynomial.algHom_ext
    intro i
    change g (f (k r b (X i))) = k r b (X i)
    rw [fx]
    apply (both_units r b hr).2.mul_left_cancel
    rw [← gy,← gt,← map_mul,tz]
  · apply IsLocalization.algHom_ext (Submonoid.powers (t r b))
    apply ext (R := U r b) r b
    · change f (g (j r b (t r b))) = j r b (t r b)
      rw [gt,fs]
    · intro i
      change f (g (j r b (y r b i))) = j r b (y r b i)
      rw [gy,map_mul,fs,fx,tz]

#print axioms stereoEquiv
end Kap15.H4Coordinates.Cuts.Pencil.Stereo
end
