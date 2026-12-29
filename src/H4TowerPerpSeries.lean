import H4EulerRelation

/-! # 動く超平面を切った後の逆級数の係数

作用素の非可換環で、直線の作用を右に置いて計算する。
射影束の階数による打ち切りは逆級数を取った後に使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.Work.T06
open H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Perp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open PowerSeries
variable {R : Type} [Ring R] {a b : ℕ → R} {u : R}

private theorem forward (ha : a 0 = 1) (hb : b 0 = 1)
    (hs : ∀ n, b (n+1) = a (n+1) + u * a n) :
    PowerSeries.mk b = (1 + C u * X) * PowerSeries.mk a := by
  rw [add_mul,one_mul,mul_assoc]
  ext n : 1
  cases n with
  | zero =>
    rw [map_add,coeff_mk,coeff_mk,hb,ha,← show (constantCoeff (C u * (X * PowerSeries.mk a))) =
      coeff 0 (C u * (X * PowerSeries.mk a)) from (coeff_zero_eq_constantCoeff_apply _).symm]
    simp
  | succ n =>
    rw [map_add,coeff_mk,coeff_mk,coeff_C_mul,← pow_one (X : PowerSeries R),
      coeff_X_pow_mul,coeff_mk,hs]

theorem inverse_step (ha : a 0 = 1) (hb : b 0 = 1)
    (hs : ∀ n, b (n+1) = a (n+1) + u * a n) (n : ℕ) :
    Projective.chern a (n+1) = Projective.chern b (n+1) + Projective.chern b n * u := by
  have e : (PowerSeries.mk a).invOfUnit 1 =
      (PowerSeries.mk b).invOfUnit 1 * (1 + C u * X) := by
    calc
      _ = (PowerSeries.mk b).invOfUnit 1 * PowerSeries.mk b *
          (PowerSeries.mk a).invOfUnit 1 := by rw [invOfUnit_mul _ _ (Projective.constant _ hb),one_mul]
      _ = _ := by
        rw [mul_assoc,forward ha hb hs,mul_assoc,mul_invOfUnit _ _ (Projective.constant _ ha),mul_one]
  rw [Projective.chern,e,mul_add,mul_one,map_add,← mul_assoc,← pow_one (X : PowerSeries R),
    coeff_mul_X_pow,coeff_mul_C]
  rfl

theorem inverse_line (ha : a 0 = 1) (hb : b 0 = 1)
    (hs : ∀ n, b (n+1) = a (n+1) + u * a n) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), Projective.chern a i * (-u)^(n-i) = Projective.chern b n := by
  induction n with
  | zero => simp [chern_zero _ ha,chern_zero _ hb]
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,inverse_step ha hb hs n]
    have e : ∑ i ∈ Finset.range (n+1), Projective.chern a i * (-u)^(n+1-i) =
        Projective.chern b n * (-u) := by
      rw [← ih,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show n+1-i = n-i+1 by have := Finset.mem_range.mp hi; omega,pow_succ,mul_assoc]
    rw [e,mul_neg,add_left_comm,neg_add_cancel,add_zero]

#print axioms inverse_step
#print axioms inverse_line
end H4.Stacks433.Perp
end
