import H4LinesWeight

/-! # 六直線の各超平面作用を重みの掛け算に変換する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

variable {n : ℕ}

theorem measure_zero (v : Fin n → ℚ) (i : Fin n) (x : CH (spaces n).Y 0) :
    measure n v 0 (axis (spaces n) i x) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [measure_succ,Finset.sum_range_one]
    cases i using Fin.cases with
    | zero =>
      change v 0 ^ 0 * measure n _ 0
        (pick (spaces n) 0 0 (axis (more (spaces n)) 0 x)) = 0
      rw [pick_head_zero,map_zero,mul_zero]
    | succ i =>
      change v 0 ^ 0 * measure n _ 0
        (pick (spaces n) 0 0 (axis (more (spaces n)) i.succ x)) = 0
      rw [pick_tail,ih,mul_zero]

theorem measure_axis (v : Fin n → ℚ) (i : Fin n) (d : ℕ) (hd : d < 14)
    (x : CH (spaces n).Y 0) :
    measure n v (d+1) (axis (spaces n) i x) = v i * measure n v d x := by
  induction n generalizing d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [measure_succ,measure_succ v d,Finset.mul_sum]
    cases i using Fin.cases with
    | zero =>
      rw [Finset.sum_range_succ']
      have h : pick (spaces n) 0 0 (axis (spaces (n+1)) 0 x) = 0 := pick_head_zero _ x
      rw [h,map_zero,mul_zero,add_zero]
      apply Finset.sum_congr rfl
      intro r hr
      have a : r < 14 := by rw [Finset.mem_range] at hr; omega
      have e : pick (spaces n) 0 (r+1) (axis (spaces (n+1)) 0 x) =
          pick (spaces n) 0 r x := pick_head _ r a x
      rw [e,Nat.succ_sub_succ_eq_sub,pow_succ',mul_assoc]
    | succ i =>
      have h (r : ℕ) : pick (spaces n) 0 r (axis (spaces (n+1)) i.succ x) =
          axis (spaces n) i (pick (spaces n) 0 r x) := pick_tail _ i r x
      rw [Finset.sum_range_succ,h,Nat.sub_self,measure_zero,mul_zero,add_zero]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [h,show d+1-r = d-r+1 by omega,ih _ i _ (by omega)]
      exact mul_left_comm .. 

theorem measure_pow (v : Fin n → ℚ) (i : Fin n) (d k : ℕ) (hd : d+k ≤ 14)
    (x : CH (spaces n).Y 0) :
    measure n v (d+k) ((axis (spaces n) i ^ k) x) = v i ^ k * measure n v d x := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mul]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',← Nat.add_assoc]
    exact (measure_axis v i (d+k) (by omega) ((axis (spaces n) i ^ k) x)).trans
      (by rw [ih (by omega),mul_assoc])

#check measure_pow
#print axioms measure_pow
end H4.Stacks433.EulerGeometry.Lines
end
