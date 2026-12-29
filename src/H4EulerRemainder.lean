import H4EulerIntegration

/-! # 二次補正の相対項の積分

一次式を二度適用し、三乗の対の和を引く。整数では相対次元 5 以上で消える。
法 8 に移すと相対次元 3, 4 の項も消える。
-/
noncomputable section
open H4.LM H4.Work.T06
open scoped IsMulCommutative
namespace H4.Stacks433.EulerGeometry
set_option maxHeartbeats 1200000

section
variable {R : Type} [Ring R]

/-- 超平面の冪の順像。 -/
def powerImage (r : ℕ) (a : ℕ → R) (j : ℕ) : R :=
  if r ≤ j then a (j-r) else 0

/-- 超平面の冪の順像 b に対し、相対一次項を掛けた後の順像。 -/
def cubicImage (r : ℕ) (a b : ℕ → R) (j : ℕ) : R :=
  -(b j * Todd.t a) - (r+1) • b (j+3) + 3 * (b (j+2) * a 1) +
    3 * (b (j+1) * a 1 * a 1) - 6 * (b (j+1) * a 2)

def relativeImage (r : ℕ) (a : ℕ → R) : R :=
  4 * cubicImage r a (cubicImage r a (powerImage r a)) 0 - 7 * pairSum r a

def remainder (r : ℕ) (a : ℕ → R) : R :=
  if r = 1 then 4 * (a 1 ^ 5 + a 1 * a 4 + a 2 * a 3 + a 5)
  else if r = 2 then 4 * a 2 ^ 2 else 0

variable {S : Type} [Ring S]

theorem map_relativeImage (φ : R →+* S) (r : ℕ) (a : ℕ → R) :
    φ (relativeImage r a) = relativeImage r (φ ∘ a) := by
  simp only [relativeImage,cubicImage,powerImage,map_pairSum,Todd.t,Todd.s3,Function.comp_apply,
    map_sub,map_add,map_mul,map_neg,map_nsmul,map_pow,map_ofNat,apply_ite φ,map_zero]

theorem map_remainder (φ : R →+* S) (r : ℕ) (a : ℕ → R) :
    φ (remainder r a) = remainder r (φ ∘ a) := by
  simp only [remainder,Function.comp_apply,map_add,map_mul,map_pow,map_ofNat,apply_ite φ,map_zero]

end

section
variable {R : Type} [Ring R]

/-- d = 1, 2, 3, 4 で残る作用。零次元の射影束には用いない。 -/
def integralRemainder (d : ℕ) (a : ℕ → R) : R :=
  if d = 1 then 4 * (21*a 1^5 - 70*a 1^3*a 2 + 96*a 1^2*a 3 + 6*a 1*a 2^2 -
    75*a 1*a 4 - 3*a 2*a 3 + 25*a 5)
  else if d = 2 then 4 * (34*a 1^4 - 102*a 1^2*a 2 + 108*a 1*a 3 + 9*a 2^2 - 54*a 4)
  else if d = 3 then 24 * (5*a 1^3 - 12*a 1*a 2 + 8*a 3)
  else if d = 4 then 16 * (3*a 1^2 - 5*a 2)
  else 0

theorem map_integralRemainder {S : Type} [Ring S] (φ : R →+* S) (d : ℕ) (a : ℕ → R) :
    φ (integralRemainder d a) = integralRemainder d (φ ∘ a) := by
  simp only [integralRemainder,Function.comp_apply,apply_ite φ,map_zero,map_add,
    map_sub,map_mul,map_pow,map_ofNat]

end

theorem relative_integer_comm {R : Type} [CommRing R] (a : ℕ → R) (ha : a 0 = 1)
    (d : ℕ) (hd : 0 < d) : relativeImage d a = integralRemainder d a := by
  rw [relativeImage]
  rcases lt_or_ge 6 d with h|h
  · have low (l : List ℕ) (e : l.sum = 6) : evalPowers d a l 0 = 0 :=
      eval_low _ _ _ _ (by omega)
    dsimp only [pairSum]
    rw [low [2,2,2] rfl,low [3,2,1] rfl,low [3,3] rfl,low [4,1,1] rfl,
      low [4,2] rfl,low [5,1] rfl,low [6] rfl]
    have drop (n : ℕ) (e : n ≤ 6) : powerImage d a n = 0 := if_neg (by omega)
    simp only [cubicImage,Nat.reduceAdd]
    simp [integralRemainder,show d ≠ 1 by omega,show d ≠ 2 by omega,show d ≠ 3 by omega,
      show d ≠ 4 by omega,drop 0 (by decide),drop 1 (by decide),drop 2 (by decide),
      drop 3 (by decide),drop 4 (by decide),drop 5 (by decide),drop 6 (by decide)]
  interval_cases d
  · rw [pair_one a ha]
    norm_num [integralRemainder,cubicImage,powerImage,Todd.t,Todd.s3,ha,nsmul_eq_mul]
    ring
  · rw [pair_two a ha]
    norm_num [integralRemainder,cubicImage,powerImage,Todd.t,Todd.s3,ha,nsmul_eq_mul]
    ring
  · rw [pair_three a ha]
    norm_num [integralRemainder,cubicImage,powerImage,Todd.t,Todd.s3,ha,nsmul_eq_mul]
    ring
  · rw [pair_four a ha]
    norm_num [integralRemainder,cubicImage,powerImage,Todd.t,Todd.s3,ha,nsmul_eq_mul]
    ring
  · rw [pair_five a ha]
    norm_num [integralRemainder,cubicImage,powerImage,Todd.t,Todd.s3,ha,nsmul_eq_mul]
    ring
  · rw [pair_six a ha]
    norm_num [integralRemainder,cubicImage,powerImage,Todd.t,Todd.s3,ha,nsmul_eq_mul]

theorem relative_integer {R : Type} [Ring R] (d : ℕ) (a : ℕ → R) (ha : a 0 = 1)
    (aa : ∀ i j, Commute (a i) (a j)) (hd : 0 < d) :
    relativeImage d a = integralRemainder d a := by
  have := generated_comm a a aa aa aa
  let φ := (generated a a).subtype
  have h := congrArg φ (relative_integer_comm (genLeft a a) (Subtype.ext ha) d hd)
  rw [map_relativeImage,map_integralRemainder] at h
  exact h

#print axioms relative_integer

theorem relative_comm {R : Type} [CommRing R] (a : ℕ → R) (ha : a 0 = 1)
    (h8 : (8 : R) = 0) (r : ℕ) (hr : 0 < r) : relativeImage r a = remainder r a := by
  rw [relative_integer_comm a ha r hr]
  rcases lt_or_ge 4 r with h|h
  · simp [integralRemainder,remainder,show r ≠ 1 by omega,show r ≠ 2 by omega,
      show r ≠ 3 by omega,show r ≠ 4 by omega]
  interval_cases r
  · norm_num [integralRemainder,remainder]
    linear_combination (10*a 1^5 - 35*a 1^3*a 2 + 48*a 1^2*a 3 + 3*a 1*a 2^2 -
      38*a 1*a 4 - 2*a 2*a 3 + 12*a 5) * h8
  · norm_num [integralRemainder,remainder]
    linear_combination (17*a 1^4 - 51*a 1^2*a 2 + 54*a 1*a 3 + 4*a 2^2 - 27*a 4) * h8
  · norm_num [integralRemainder,remainder]
    linear_combination (15*a 1^3 - 36*a 1*a 2 + 24*a 3) * h8
  · norm_num [integralRemainder,remainder]
    linear_combination (6*a 1^2 - 10*a 2) * h8

#print axioms relative_comm

theorem relative_image {R : Type} [Ring R] (r : ℕ) (a : ℕ → R) (ha : a 0 = 1)
    (aa : ∀ i j, Commute (a i) (a j)) (h8 : (8 : R) = 0) (hr : 0 < r) :
    relativeImage r a = remainder r a := by
  have := generated_comm a a aa aa aa
  let φ := (generated a a).subtype
  have e := relative_comm (genLeft a a) (Subtype.ext ha) (Subtype.ext (by
    change φ 8 = φ 0
    rw [map_ofNat,map_zero,h8])) r hr
  have t := congrArg φ e
  rw [map_relativeImage,map_remainder] at t
  exact t

#print axioms relative_image
end H4.Stacks433.EulerGeometry
end
