import H4EulerNewton

/-!
# 六次の補正項に現れる三乗の対の和

ひねった Segre 作用の各単項式に射影公式を適用する。
入力のリストは作用を適用する順。j は既に現れた負の超平面類の冪。
-/
noncomputable section
open H4.LM H4.Work.T06
open scoped IsMulCommutative
namespace H4.Stacks433.EulerGeometry
set_option maxHeartbeats 1700000

section
variable {R : Type} [Ring R]

def evalPowers (r : ℕ) (a : ℕ → R) : List ℕ → ℕ → R
  | [], j => if r ≤ j then (-1)^j * a (j-r) else 0
  | n::ns, j => ∑ i ∈ Finset.range (n+1),
      (r+n).choose (n-i) • (evalPowers r a ns (j+(n-i)) * a i)

def pairSum (r : ℕ) (a : ℕ → R) : R :=
  let t := fun l => evalPowers r a l 0
  t [2,2,2] - 3*t [3,2,1] + 3*t [3,3] + 3*t [4,1,1] -
    3*t [4,2] - 3*t [5,1] + 3*t [6]

theorem eval_low (r : ℕ) (a : ℕ → R) (l : List ℕ) (j : ℕ) (h : j+l.sum < r) :
    evalPowers r a l j = 0 := by
  induction l generalizing j with
  | nil =>
    simp only [List.sum_nil,Nat.add_zero] at h
    rw [evalPowers,if_neg h.not_ge]
  | cons n l ih =>
    rw [List.sum_cons] at h
    rw [evalPowers]
    apply Finset.sum_eq_zero
    intro i _
    rw [ih _ (by omega),zero_mul,smul_zero]

end

section
variable {R : Type} [CommRing R] (a : ℕ → R) (ha : a 0 = 1)

include ha in
theorem pair_one : pairSum 1 a =
    4 * (-9 * (a 1)^2 * a 3 + 6 * a 1 * (a 2)^2 + 9 * a 1 * a 4 - 3 * a 2 * a 3 - 3 * a 5) := by
  norm_num [pairSum,evalPowers,Finset.sum_range_succ,Nat.choose,ha,nsmul_eq_mul]
  ring

include ha in
theorem pair_two : pairSum 2 a = 4 * (- (a 1)^4 + 3 * (a 1)^2 * a 2 - 18 * a 1 * a 3 + 9 * (a 2)^2 + 9 * a 4) := by
  norm_num [pairSum,evalPowers,Finset.sum_range_succ,Nat.choose,ha,nsmul_eq_mul]
  ring

include ha in
theorem pair_three : pairSum 3 a = 4 * (-5 * (a 1)^3 + 12 * a 1 * a 2 - 8 * a 3) := by
  norm_num [pairSum,evalPowers,Finset.sum_range_succ,Nat.choose,ha,nsmul_eq_mul]
  ring

include ha in
theorem pair_four : pairSum 4 a = 4 * (-9 * (a 1)^2 + 15 * a 2) := by
  norm_num [pairSum,evalPowers,Finset.sum_range_succ,Nat.choose,ha,nsmul_eq_mul]
  ring

include ha in
theorem pair_five : pairSum 5 a = 4 * (0) := by
  norm_num [pairSum,evalPowers,Finset.sum_range_succ,Nat.choose,ha,nsmul_eq_mul]
  ring

include ha in
theorem pair_six : pairSum 6 a = 4 * (7) := by
  norm_num [pairSum,evalPowers,Finset.sum_range_succ,Nat.choose,ha,nsmul_eq_mul]

include ha in
theorem pair_multiple (r : ℕ) (hr : 0 < r) : ∃ d : R, pairSum r a = 4 * d := by
  rcases lt_or_ge 6 r with h | h
  · refine ⟨0,?_⟩
    dsimp only [pairSum]
    have low (l : List ℕ) (e : l.sum = 6) : evalPowers r a l 0 = 0 :=
      eval_low _ _ _ _ (by omega)
    rw [low [2,2,2] rfl,low [3,2,1] rfl,low [3,3] rfl,low [4,1,1] rfl,
      low [4,2] rfl,low [5,1] rfl,low [6] rfl]
    simp
  interval_cases r
  · exact ⟨_,pair_one a ha⟩
  · exact ⟨_,pair_two a ha⟩
  · exact ⟨_,pair_three a ha⟩
  · exact ⟨_,pair_four a ha⟩
  · exact ⟨_,pair_five a ha⟩
  · exact ⟨_,pair_six a ha⟩

end

end H4.Stacks433.EulerGeometry
