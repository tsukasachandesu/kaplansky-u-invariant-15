import H4EulerSecond
import H4TwoSecondNewton

/-!
# 六平面の射影閉包から通常の Chern 根の座標への変換

切断で作った作用は根ごとに補正した作用と整数係数では異なる。
一次項の差の半分を y、その一次補正を dy とすると、
二次項の差は 2dy + 4z となる。すべての計算は分母を使わない。
-/
noncomputable section
open H4.LM H4.LM.Truncated H4.Work.T06
open H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Euler
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096
variable {R : Type} [CommRing R] (a : ℕ → R)

def y1 : R := 3 * (a 1*a 3 - a 2*a 2)
def y2 : R := 2 * (a 1*a 1*a 3) + a 1*a 4 - 4 * (a 2*a 3) + 3 * a 5

def dy1 : R :=
  let d := firstPolynomial a
  3 * ((a 1*d 3 + d 1*a 3) - (a 2*d 2 + d 2*a 2))

def dy2 : R :=
  let d := firstPolynomial a
  2 * (a 1*a 1*d 3 + (a 1*d 1 + d 1*a 1)*a 3) + (a 1*d 4 + d 1*a 4) -
    4 * (a 2*d 3 + d 2*a 3) + 3 * d 5

def z1 : R := a 1*a 1*a 5 + a 1*a 3*a 3 + a 1*a 6 + a 2*a 5
def z2 : R := a 1*a 1*a 6 + a 1*a 3*a 4 + a 2*a 6

theorem linear_one : firstPolynomial a 1 - 2*y1 a = a 1^4 := by
  norm_num [firstPolynomial,Todd.t,Todd.s3,y1,nsmul_eq_mul]
  ring

theorem linear_two : firstPolynomial a 2 - 2*y2 a = firstNewton a := by
  norm_num [firstPolynomial,Todd.t,Todd.s3,y2,firstNewton,nsmul_eq_mul]
  ring

variable (h : a 0 = 1)
include h

/-- 超平面で七回切った場合の二次項。 -/
theorem raw_one : secondPolynomial 6 a 1 =
    4*a 1^7 + 84*a 1^4*a 3 - 84*a 1^3*a 2^2 + 58*a 1^3*a 4 - 174*a 1^2*a 2*a 3 +
    78*a 1^2*a 5 + 116*a 1*a 2^3 - 312*a 1*a 2*a 4 + 234*a 1*a 3^2 := by
  norm_num [secondPolynomial,tangentSquare,tangentTerm,firstPolynomial,Todd.t,Todd.s3,
    pairAt,evalPowers,Finset.sum_range_succ,Nat.choose,h,nsmul_eq_mul]
  ring

/-- 超平面で八回切った場合の二次項。 -/
theorem raw_two : secondPolynomial 6 a 2 =
    4*a 1^6*a 2 + 24*a 1^5*a 3 - 24*a 1^4*a 2^2 + 60*a 1^4*a 4 - 96*a 1^3*a 2*a 3 +
    80*a 1^3*a 5 + 36*a 1^2*a 2^3 - 258*a 1^2*a 2*a 4 + 114*a 1^2*a 3^2 +
    60*a 1^2*a 6 + 72*a 1*a 2^2*a 3 - 210*a 1*a 2*a 5 + 114*a 1*a 3*a 4 +
    24*a 1*a 7 - 7*a 2^4 + 144*a 2^2*a 4 - 108*a 2*a 3^2 - 132*a 2*a 6 +
    318*a 3*a 5 - 210*a 4^2 + 4*a 8 := by
  norm_num [secondPolynomial,tangentSquare,tangentTerm,firstPolynomial,Todd.t,Todd.s3,
    pairAt,evalPowers,Finset.sum_range_succ,Nat.choose,h,nsmul_eq_mul]
  ring

theorem quadratic_one (h8 : (8 : R) = 0) :
    secondPolynomial 6 a 1 - 2*dy1 a - 4*z1 a = 4*a 1^7 := by
  rw [raw_one a h]
  norm_num [dy1,z1,firstPolynomial,Todd.t,Todd.s3,nsmul_eq_mul]
  linear_combination (9*a 1^4*a 3 - 9*a 1^3*a 2^2 + 5*a 1^3*a 4 - 15*a 1^2*a 2*a 3 +
    7*a 1^2*a 5 + 10*a 1*a 2^3 - 30*a 1*a 2*a 4 + 22*a 1*a 3^2 - 2*a 1*a 6 + a 2*a 5) * h8

theorem quadratic_two (h8 : (8 : R) = 0) :
    secondPolynomial 6 a 2 - 2*dy2 a - 4*z2 a = newtonQ a := by
  rw [raw_two a h]
  norm_num [dy2,z2,firstPolynomial,Todd.t,Todd.s3,nsmul_eq_mul,newtonQ,secondTerms,wordValue]
  linear_combination (2*a 1^5*a 3 + 5*a 1^4*a 4 - 14*a 1^3*a 2*a 3 + 8*a 1^3*a 5 -
    21*a 1^2*a 2*a 4 + 12*a 1^2*a 3^2 + 2*a 1^2*a 6 + 18*a 1*a 2^2*a 3 - 25*a 1*a 2*a 5 +
    11*a 1*a 3*a 4 + a 1*a 7 + 10*a 2^2*a 4 - 18*a 2*a 3^2 - 6*a 2*a 6 + 43*a 3*a 5 -
    25*a 4^2 - 7*a 8) * h8

#print axioms linear_one
#print axioms linear_two
#print axioms quadratic_one
#print axioms quadratic_two
end H4.Stacks433.Two.Euler
