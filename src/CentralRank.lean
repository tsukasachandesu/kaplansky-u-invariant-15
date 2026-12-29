import Corner

/-!
# An elementary centralizer criterion in coindex two

For any nonzero element x commuting with P and Z, the image of left
multiplication by x contains two nonzero principal ideals, one from each
sign of P. This forces the image to be the entire algebra.
-/
namespace Kap15
open Module
variable {F A : Type} [Field F] [Ring A] [Algebra F A]

theorem no_signed_kernel [NeZero (2:F)] {t : F} (ht : t ≠ 0)
    {P Z x : A} (hu : IsUnit Z) (hZ : P*Z = -(Z*P))
    (hm : Z*x = x*Z) (hx : x ≠ 0) :
    (algebraMap F A t + P)*x ≠ 0 := by
  let c := algebraMap F A t
  have hc : IsUnit c := (isUnit_iff_ne_zero.mpr ht).map (algebraMap F A)
  have hcz : c * Z = Z * c := Algebra.commutes t Z
  intro he
  change (c+P)*x = 0 at he
  have hd : (c-P)*x = 0 := by
    apply hu.mul_right_cancel
    calc
      _ = Z * ((c+P)*x) := by
        rw [mul_assoc,←hm,←mul_assoc,←mul_assoc,sub_mul,hcz,hZ,sub_neg_eq_add,mul_add]
      _ = _ := by rw [he,mul_zero,zero_mul]
  have hz : (2:F) • (c*x) = 0 := by
    rw [two_smul]
    rw [add_mul] at he
    rw [sub_mul] at hd
    rw [sub_eq_zero.mp hd] at he ⊢
    exact he
  exact hx (hc.mul_left_cancel (show c*x = c*0 by
    rw [mul_zero]; exact (smul_eq_zero.mp hz).resolve_left (NeZero.ne _)))

theorem half_minimum (hi : IndexBound F 6 A) (hd : finrank F A = 16384)
    (x : A) (hx : x ≠ 0) : 8192 ≤ idealRank F x := by
  have h := hi.ranks x hx
  rw [hd] at h
  by_contra! hl
  have hp := Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)
  exact (not_lt.mpr h) hp

theorem central_regular [NeZero (2:F)] (hi : IndexBound F 6 A) (hd : finrank F A = 16384)
    {t : F} (ht : t ≠ 0) {P Z x y : A} (hp : P*P = algebraMap F A (t*t))
    (hu : IsUnit Z) (hZ : P*Z = -(Z*P)) (hx : P*x = x*P) (hm : Z*x = x*Z)
    (hxy : x*y = 0) : x = 0 ∨ y = 0 := by
  have := hi.finite
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  by_cases hy0 : y = 0
  · exact Or.inr hy0
  exfalso
  let c := algebraMap F A t
  let f := LinearMap.mulLeft F x
  have hy : LinearMap.range (LinearMap.mulLeft F y) ≤ LinearMap.ker f := by
    rintro _ ⟨z,rfl⟩
    change x * (y*z) = 0
    rw [←mul_assoc,hxy,zero_mul]
  have hk := (half_minimum hi hd y hy0).trans (Submodule.finrank_mono hy)
  have hr := LinearMap.finrank_range_add_finrank_ker f
  let w := (c+P)*x
  have hw : w ≠ 0 := no_signed_kernel ht hu hZ hm hx0
  have hw' : w = x*(c+P) := by
    rw [mul_add,←hx,← (show c*x = x*c from Algebra.commutes t x),←add_mul]
  have hsub : LinearMap.range (LinearMap.mulLeft F w) ≤ LinearMap.range f := by
    rintro _ ⟨z,rfl⟩
    exact ⟨(c+P)*z,show x*((c+P)*z) = w*z by rw [←mul_assoc,hw']⟩
  have he : LinearMap.range (LinearMap.mulLeft F w) = LinearMap.range f := by
    apply Submodule.eq_of_le_of_finrank_le hsub
    refine le_trans ?_ (half_minimum hi hd w hw)
    omega
  have ht' := no_signed_kernel (neg_ne_zero.mpr ht) hu hZ hm hx0
  apply ht'
  have hmem : x ∈ LinearMap.range (LinearMap.mulLeft F w) := by
    rw [he]
    exact ⟨1,mul_one x⟩
  obtain ⟨z,hz⟩ := hmem
  change w*z = x at hz
  have hc : P*P = c*c := by rw [hp,map_mul]
  have he' : (-c+P)*(c+P) = 0 := by
    rw [add_mul,neg_mul,mul_add,mul_add,hc,
      ← (show c*P = P*c from Algebra.commutes t P),add_comm (c*P),neg_add_cancel]
  rw [map_neg,←hz]
  change (-c+P)*(((c+P)*x)*z) = 0
  rw [←mul_assoc,←mul_assoc,he',zero_mul,zero_mul]

end Kap15
#print axioms Kap15.central_regular

