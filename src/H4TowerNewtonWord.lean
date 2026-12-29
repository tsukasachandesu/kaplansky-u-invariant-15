import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # 旗の第九測定値に対する一次補正

添字は Chern 類の実際の次数。各入射で法束の一次式から
射影束の相対接束を引く。二で割った Chern 作用素は導入しない。
-/
namespace H4.Tower.Newton
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1700000

def term (a : ℕ → R) (i : ℕ) : R :=
  (a 1 ^ 3 - 3*a 1*a 2 + 3*a 3) * a i +
    3*(a 1 ^ 2 - 2*a 2)*a (i+1) + 3*a 1*a (i+2) + ((i:R)-8)*a (i+3)

def changeNine (a : ℕ → R) : R :=
  term a 3 * a 4 * a 5 * a 6 * a 7 +
  a 3 * term a 4 * a 5 * a 6 * a 7 +
  a 3 * a 4 * term a 5 * a 6 * a 7 +
  a 3 * a 4 * a 5 * term a 6 * a 7 +
  a 3 * a 4 * a 5 * a 6 * term a 7

section
variable (c u v w t p q r d : R)
  (I : Set R) (hI : (2:R) ∈ I) (hu : u ∈ I) (hV : v ∈ I) (hW : w ∈ I)
  (hT : t ∈ I) (hP : p ∈ I) (hQ' : q ∈ I)
  (ht : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x*y*z*t^2 = 0)
  (hp : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x*y*z*p^2 = 0)
  (hq : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x*y*z*q^2 = 0)
  (hv : v^2 = 2*(p - c*t + u*w))
  (hw : w^2 = 2*(c*q - r - u*p + v*t))
  (hd : d = c^2 - 2*u)
  (h7 : d^3*c + d^2*v + d*t + q = 0)
  (h8 : d^4 + d^3*u + d^2*w + d*p + r = 0)
include hI hu hV hW hT hP ht hp hv hw

private theorem squares :
    w^2*t*p = 2*(c*q-r)*t*p ∧ v^2*w*t*p = 4*u*(c*q-r)*t*p := by
  have hw' : w^2*t*p = 2*(c*q-r)*t*p := by
    linear_combination t*p*hw - hp 2 hI u hu t hT + ht 2 hI v hV p hP
  refine ⟨hw',?_⟩
  linear_combination w*t*p*hv + hp 2 hI w hW t hT - c*(ht 2 hI w hW p hP) + 2*u*hw'

include hd h7 h8 in
private theorem last_pair :
    c^2*(r-c*q)*v*w*t*p =
      c*t*p*(2*d^2*(2*u*(c^2-u)-c*v)*(c*q-r) - u*v*w*q) := by
  obtain ⟨w2,v2⟩ := squares c u v w t p q r I hI hu hV hW hT hP ht hp hv hw
  have eq : r-c*q = d^3*u - d^2*(w-c*v) - d*(p-c*t) := by
    linear_combination h8 - c*h7 - d^3*hd
  linear_combination c^2*v*w*t*p*eq + c*u*v*w*t*p*h7 +
    c*d^2*(c^2-u)*v2 - c^2*v*d^2*w2 +
    (c^3-c*u)*d*(ht v hV w hW p hP) - c^2*d*(hp v hV w hW t hT)

include hQ' hq hd h7 h8 in
/-- 法 64 の交点計算。五個の因子を掛けた場合の重複だけを消す。 -/
theorem total
    (a : ℕ → R) (h1 : a 1 = c) (h2 : a 2 = u) (h3 : a 3 = v) (h4 : a 4 = w)
    (h5 : a 5 = t) (h6 : a 6 = p) (hQ : a 7 = q) (hR : a 8 = r)
    (h9 : a 9 = 0) (h10 : a 10 = 0) :
    ∃ x y : R, changeNine a =
      -3*(v*w*p*q*r) + 3*(c*v*w*t*q*r) + 2*(t*p*q*x + t*p*r*y) := by
  obtain ⟨w2,v2⟩ := squares c u v w t p q r I hI hu hV hW hT hP ht hp hv hw
  have e := last_pair c u v w t p q r d I hI hu hV hW hT hP ht hp hv hw hd h7 h8
  refine ⟨3*c^2*d^2*(2*u*(c^2-u)-c*v) + 4*c^3*v*w - 9*c*u*v*w,
    -3*c*d^2*(2*u*(c^2-u)-c*v) - 3*u*v*w - (30*u+3*d)*q, ?_⟩
  norm_num only [changeNine,term,Nat.reduceAdd,Nat.cast_ofNat,h1,h2,h3,h4,h5,h6,hQ,hR,h9,h10]
  rw [hd] at e ⊢
  linear_combination 3*e + 15*q*v2 + 3*(c^2-2*u)*q*w2 +
    3*c*(ht w hW p hP q hQ') + 3*(c^2-2*u)*(ht v hV p hP q hQ') -
    5*(hp w hW t hT q hQ') + 3*c*(hp v hV t hT q hQ') +
    3*(c^2-2*u)*(hp v hV w hW q hQ') -
    4*(hq v hV t hT p hP) + 3*c*(hq v hV w hW p hP) +
    3*(c^2-2*u)*(hq v hV w hW t hT) +
    60*c*(hq u hu t hT p hP) + 3*(c^2-2*u)*c*(hq 2 hI t hT p hP)
end
#print axioms total
end H4.Tower.Newton
