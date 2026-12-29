import H4EulerGroundScale

/-!
# 法 2 での商束の一次作用

分裂した十五次元の二次形式では二次以上の商束作用が消える。
逆級数を階数六で打ち切ると一次作用の七乗も消える。
このとき一次作用に付く補正は四乗と零になる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T06 H4.Work.T10 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.LM.BaseChange
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Ground.Split
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000

attribute [local instance] noethStage stageIntegral rootsChar

section
variable {R : Type} [Ring R] (a : ℕ → R) (h : ∀ i, 2 ≤ i → a i = 0)
include h

/-- 評価する積のどの項にも二次以上の因子が一つは現れる。 -/
theorem eval_high (r : ℕ) (l : List ℕ) (j : ℕ) (hj : r + 1 + l.length < j + l.sum) :
    evalPowers r a l j = 0 := by
  induction l generalizing j with
  | nil =>
    rw [List.length_nil,List.sum_nil] at hj
    rw [evalPowers,if_pos (by omega),h _ (by omega),mul_zero]
  | cons n l ih =>
    rw [List.length_cons,List.sum_cons] at hj
    rw [evalPowers]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : 2 ≤ i
    · rw [h i hi,mul_zero,smul_zero]
    rw [ih _ (by omega),zero_mul,smul_zero]

theorem pair_high (r i : ℕ) : pairAt r a (r+i) = 0 := by
  dsimp only [pairAt]
  simp (disch := simp; omega) only [eval_high a h,mul_zero,sub_zero,add_zero]

theorem first_single : firstPolynomial a 1 = a 1 ^ 4 := by
  norm_num [firstPolynomial,Todd.t,Todd.s3,h 2 (by decide),h 3 (by decide),h 4 (by decide)]
  rw [show (4:ℕ) = 3+1 from rfl,pow_succ' (a 1) 3]

theorem second_single (r : ℕ) (h2 : (2 : R) = 0) : secondPolynomial r a 1 = 0 := by
  have h4 : (4:R) = 0 := by rw [show (4:R) = 2+2 by norm_num,h2,add_zero]
  have ht : tangentTerm r a 4 = 0 := by
    norm_num [tangentTerm,firstPolynomial,h 4 (by decide),h 5 (by decide),h 6 (by decide),
      h 7 (by decide)]
  rw [secondPolynomial,h4,pair_high a h,show 1+3=4 from rfl,ht,h (1+6) (by decide)]
  simp

#print axioms first_single
#print axioms second_single
end

variable {F : Type} [Field F] (f : K₀ →+* F)

def q : ℕ → AddMonoid.End (CH (model f) 2) :=
  letI := charZero_stage f
  A3.act (Family.proj f) 2 (A4.segreSeries (bundle f) (hyperplane f) 5)

theorem q_reduce (i : ℕ) (x : CH (model f) 0) :
    reduce 2 (Q f i x) = q f i (reduce 2 x) := by
  have := charZero_stage f
  rw [quotient_action,A3.act_reduce,q]

theorem split_high (i : ℕ) (hi : 2 ≤ i) : q ((Family.inclusion f).comp f) i = 0 := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := reduce_surjective 2 z
  rw [← q_reduce]
  exact split_even f i hi x

theorem closed_high [IsAlgClosed F] (i : ℕ) (hi : 2 ≤ i) : q f i = 0 := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := reduce_surjective 2 z
  rw [← q_reduce]
  exact closed_even f i hi x

section
variable {Y : Scheme.{0}} (b : H4.Generic.Cycles.Frame.Op Y) (c : ℕ → AddMonoid.End (CH Y 2))
    (e : ∀ i x, reduce 2 (quotientChern b i x) = c i (reduce 2 x))
    (h : ∀ i, 2 ≤ i → c i = 0)
include e h

private theorem rank_power (n : ℕ) (x : CH Y 0) :
    reduce 2 (rankSix b n x) = (c 1 ^ n) (reduce 2 x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have w := congrArg (reduce 2) (Diagonal.inverse_coeff b (n+1) (by omega) x)
    rw [map_add,map_sum,map_zero,Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.mpr (by omega)),Nat.add_sub_cancel,e,ih] at w
    · rw [pow_succ',eq_neg_of_add_eq_zero_left w]
      apply neg_eq_of_add_eq_zero_left
      change c 1 ((c 1 ^ n) (reduce 2 x)) + c 1 ((c 1 ^ n) (reduce 2 x)) = 0
      rw [← two_zsmul,multiple_zero]
    intro j _ hj
    rw [e,h _ (by omega),AddMonoidHom.zero_apply]

private theorem nil_seven : c 1 ^ 7 = 0 := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x,rfl⟩ := reduce_surjective 2 z
  rw [← rank_power b c e h,rankSix_seven,map_zero,AddMonoidHom.zero_apply]

end

theorem nilpotent (h : ∀ i, 2 ≤ i → q f i = 0) : q f 1 ^ 7 = 0 :=
  nil_seven (U f) (q f) (q_reduce f) h

theorem split_seventh : q ((Family.inclusion f).comp f) 1 ^ 7 = 0 :=
  nilpotent _ (split_high f)

theorem closed_seventh [IsAlgClosed F] : q f 1 ^ 7 = 0 :=
  nilpotent f (closed_high f)

#print axioms split_high
#print axioms closed_high
#print axioms split_seventh
#print axioms closed_seventh

end H4.Stacks433.Two.Ground.Split
end
