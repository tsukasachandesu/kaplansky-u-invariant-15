import H4EulerFivePolynomial

/-! # 直交関係と偶性による補正係数の簡約 -/
noncomputable section
open H4.Stacks433.EulerGeometry H4.LM
namespace H4.Stacks433.Two.Euler
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

/-- 高次作用の各因子から 2 を取り出した結果だけを記録する。 -/
structure EvenProducts {R : Type} [Ring R] (a : ℕ → R) : Prop where
  single : ∀ i, 2 ≤ i → 4 * a i = 0
  double : ∀ i j, 2 ≤ i → 2 ≤ j → 2 * a i * a j = 0
  fourth : a 2 ^ 4 = 0

section
variable {R : Type} [CommRing R] (a : ℕ → R) (h : a 0 = 1) (e : EvenProducts a)

include e in
theorem one_first : firstPolynomial a 1 = a 1^4 + 2*a 1*a 3 := by
  rw [← linear_one a,y1]
  linear_combination a 1 * e.single 3 (by decide) - 3 * e.double 2 2 (by decide) (by decide)

include e in
theorem two_first (orth : 2*a 4 - 2*a 1*a 3 + a 2^2 = 0) :
    firstPolynomial a 2 = a 1^3*a 2 + a 1^2*a 3 + a 1*a 4 + a 5 + a 2*a 3 := by
  norm_num [firstPolynomial,Todd.t,Todd.s3,nsmul_eq_mul]
  linear_combination a 1 * orth + a 1^2 * e.single 3 (by decide)
    - (a 1*a 2 + a 3) * e.single 2 (by decide)

include e h in
theorem one_second :
    secondPolynomial 5 a 1 = 4*a 1^7 + 2*a 1^3*a 4 + 2*a 1^2*a 5 := by
  rw [five_one a h,raw_one a h]
  linear_combination
    21*a 1^4 * e.single 3 (by decide)
    + (-21*a 1^3*a 2 + 29*a 1*a 2^2 - 78*a 1*a 4) * e.single 2 (by decide)
    + 14*a 1^3 * e.single 4 (by decide) + 19*a 1^2 * e.single 5 (by decide)
    - 87*a 1^2 * e.double 2 3 (by decide) (by decide)
    + 117*a 1 * e.double 3 3 (by decide) (by decide)

include e h in
theorem two_second : secondPolynomial 5 a 2 = 0 := by
  rw [five_two a h,raw_two a h]
  linear_combination
    (a 1^6 - 6*a 1^4*a 2 - 24*a 1^3*a 3 + 9*a 1^2*a 2^2 + 18*a 1*a 2*a 3 +
      36*a 2*a 4 - 27*a 3^2 - 33*a 6) * e.single 2 (by decide)
    + 6*a 1^5 * e.single 3 (by decide)
    + 15*a 1^4 * e.single 4 (by decide)
    + 20*a 1^3 * e.single 5 (by decide)
    + 15*a 1^2 * e.single 6 (by decide)
    + 6*a 1 * e.single 7 (by decide) + e.single 8 (by decide)
    - 129*a 1^2 * e.double 2 4 (by decide) (by decide)
    + 57*a 1^2 * e.double 3 3 (by decide) (by decide)
    - 105*a 1 * e.double 2 5 (by decide) (by decide)
    + 57*a 1 * e.double 3 4 (by decide) (by decide)
    + 159 * e.double 3 5 (by decide) (by decide)
    - 105 * e.double 4 4 (by decide) (by decide)
    - 7 * e.fourth

end

#print axioms one_first
#print axioms two_first
#print axioms one_second
#print axioms two_second

section
variable {R : Type} [Ring R] (a : ℕ → R)

/-- 積は作用素の合成。可換な部分環だけで計算してから元の環に戻す。 -/
structure LowTerms : Prop where
  one₁ : firstPolynomial a 1 = a 1^4 + 2*a 1*a 3
  one₂ : secondPolynomial 5 a 1 = 4*a 1^7 + 2*a 1^3*a 4 + 2*a 1^2*a 5
  two₁ : firstPolynomial a 2 = a 1^3*a 2 + a 1^2*a 3 + a 1*a 4 + a 5 + a 2*a 3
  two₂ : secondPolynomial 5 a 2 = 0

open scoped IsMulCommutative in
theorem low_terms (h : a 0 = 1) (comm : ∀ i j, Commute (a i) (a j)) (e : EvenProducts a)
    (orth : 2*a 4 - 2*a 1*a 3 + a 2^2 = 0) : LowTerms a := by
  have := generated_comm a a comm comm comm
  let f := (EulerGeometry.generated a a).subtype
  let b := genLeft a a
  have bh : b 0 = 1 := Subtype.ext h
  have be : EvenProducts b := by
    constructor
    · intro i hi
      apply (EulerGeometry.generated a a).subtype_injective
      rw [map_mul,map_ofNat,map_zero]
      exact e.single i hi
    · intro i j hi hj
      apply (EulerGeometry.generated a a).subtype_injective
      rw [map_mul,map_mul,map_ofNat,map_zero]
      exact e.double i j hi hj
    · apply (EulerGeometry.generated a a).subtype_injective
      rw [map_pow,map_zero]
      exact e.fourth
  have bo : 2*b 4 - 2*b 1*b 3 + b 2^2 = 0 := by
    apply (EulerGeometry.generated a a).subtype_injective
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
    exact orth
  have a₁ := congrArg f (one_first b be)
  have a₂ := congrArg f (one_second b bh be)
  have b₁ := congrArg f (two_first b be bo)
  have b₂ := congrArg f (two_second b bh be)
  simp only [first_map,second_map,map_add,map_mul,map_pow,map_ofNat,map_zero] at a₁ a₂ b₁ b₂
  exact ⟨a₁,a₂,b₁,b₂⟩

end

#print axioms low_terms

end H4.Stacks433.Two.Euler
end
