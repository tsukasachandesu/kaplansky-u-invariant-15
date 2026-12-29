import H4LinesComplete
import H4LinesAllDegrees

/-! # 普遍商束の全ての作用を完全対称式に変換する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines.Rays
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.Stacks433.Two H4.Work.T09.Direct
variable {d : ℕ} {x : CH Gr.scheme 0} (v : Fin 6 → ℚ)

theorem Q_degree (i : ℕ) (hx : x ∈ degree Gr.scheme 0 d) :
    Universal.U i x ∈ degree Gr.scheme 0 (d+i) :=
  Universal.act_degree Gr.structureMap Universal.series 0 i hx

private theorem cancel (n : ℕ) (x : CH Gr.scheme 0) :
    ∑ i ∈ Finset.range (n+2), C i (Universal.U (n+1-i) x) = 0 := by
  have e := congrArg (PowerSeries.coeff (n+1))
    (PowerSeries.mul_invOfUnit (totalSix Universal.sub) 1 (constant_six Universal.sub))
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_one,if_neg (Nat.succ_ne_zero n),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  have b := DFunLike.congr_fun e x
  rw [AddMonoidHom.finsetSum_apply] at b
  simp only [totalSix, PowerSeries.coeff_mk] at b
  rw [← Universal.quotient]
  exact b

private theorem measured_cancel (n : ℕ) (hd : d+(n+1) < 10)
    (hx : x ∈ degree Gr.scheme 0 d) :
    ∑ i ∈ Finset.range (n+2), sample v (d+(n+1)) (C i (Universal.U (n+1-i) x)) = 0 := by
  let y := fun i => C i (Universal.U (n+1-i) x)
  have hy (i : ℕ) (hi : i ∈ Finset.range (n+2)) : y i ∈ degree Gr.scheme 0 (d+(n+1)) := by
    rw [Finset.mem_range] at hi
    have h := C_degree i (Q_degree (n+1-i) hx)
    rwa [show d+(n+1-i)+i = d+(n+1) by omega] at h
  have h : ∑ i ∈ Finset.range (n+2), extendGr (d+(n+1)) (y i) = 0 := by
    apply zero_of_restrict six 0 _ hd
    · exact AddSubgroup.sum_mem _ fun i hi => (extendGr_spec hd (hy i hi)).1
    rw [map_sum]
    refine (Finset.sum_congr rfl (fun i hi => (extendGr_spec hd (hy i hi)).2)).trans ?_
    rw [← map_sum,show ∑ i ∈ Finset.range (n+2), y i = 0 from cancel n x,map_zero]
  exact (map_sum (measure 6 v (d+(n+1))) (fun i => extendGr (d+(n+1)) (y i))
    (Finset.range (n+2))).symm.trans (by rw [h,map_zero])

theorem sample_Q (hv : Function.Injective v) (hx : x ∈ degree Gr.scheme 0 d)
    (k : ℕ) (hd : d+k < 10) :
    sample v (d+k) (Universal.U k x) = Vieta.complete v k * sample v d x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [← Universal.quotient,quotient_zero,Vieta.complete_zero,one_mul]; rfl
    | succ n =>
      have e := measured_cancel v n hd hx
      rw [Finset.sum_range_succ',Nat.sub_zero] at e
      have t : ∑ i ∈ Finset.range (n+1), sample v (d+(n+1)) (C (i+1) (Universal.U (n+1-(i+1)) x)) =
          (∑ i ∈ Finset.range (n+1), Vieta.signed v (i+1) * Vieta.complete v (n-i)) * sample v d x := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Nat.succ_sub_succ_eq_sub,show d+(n+1) = d+(n-i)+(i+1) by omega,
          sample_C v hv (Q_degree (n-i) hx) _ (by omega),
          ih (n-i) (by omega) (by omega),mul_assoc]
      rw [t] at e
      change _ + sample v (d+(n+1)) (Universal.U (n+1) x) = 0 at e
      have a := Vieta.recurrence v n
      exact add_left_cancel (e.trans (by rw [← add_mul,add_comm,a,zero_mul]))

theorem measure_base (n : ℕ) (u : Fin n → ℚ) :
    measure n u 0 (groundClass (spaces n)) = 1 := by
  induction n with
  | zero =>
    change ((H4.FlagTests.genericCoeff pt (prime 0 (genericPoint pt))) : ℚ) = 1
    rw [H4.FlagTests.genericCoeff_prime,Int.cast_one]
  | succ n ih =>
    have e : pick (spaces n) 0 0 (groundClass (spaces (n+1))) = groundClass (spaces n) := by
      have := source_noetherian _ (ambient (spaces n))
      have h := pick_power (spaces n) 0 (by decide : 0 ≤ 14) 0 (groundClass (spaces n))
      rw [pow_zero,AddMonoid.End.one_apply,if_pos rfl] at h
      exact (congrArg (pick (spaces n) 0 0) (flatPull_top (ambient (spaces n)).f 0).symm).trans h
    rw [measure_succ,Finset.sum_range_one,e,Nat.sub_zero,ih,pow_zero,one_mul]

theorem sample_apply (hv : Function.Injective v) (l : List ℕ)
    (hx : x ∈ degree Gr.scheme 0 d) (hd : d+l.sum+l.length < 10) :
    sample v (d+l.sum+l.length) (applyList Universal.U l x) =
      (l.map (fun i => Vieta.complete v (i+1))).prod * sample v d x := by
  induction l generalizing x d with
  | nil => rw [List.map_nil,List.prod_nil,one_mul]; rfl
  | cons i l ih =>
    rw [List.sum_cons,List.length_cons] at hd
    rw [List.sum_cons,List.length_cons,show d+(i+l.sum)+(l.length+1) =
      d+(i+1)+l.sum+l.length by omega,List.map_cons,List.prod_cons]
    change sample v _ (applyList Universal.U l (Universal.U (i+1) x)) = _
    rw [ih (Q_degree (i+1) hx) (by omega),sample_Q v hv hx _ (by omega)]
    ring

/-- 既存の 20 列と同じ listWord。全ての次数 2, 5, 8 の語を一度に扱う。 -/
theorem sample_word (hv : Function.Injective v) (l : List ℕ) (hd : l.sum+l.length < 10) :
    sample v (l.sum+l.length) (listWord Universal.U l) =
      (l.map (fun i => Vieta.complete v (i+1))).prod := by
  have e := sample_apply v hv l unit_degree (by omega)
  rw [Nat.zero_add,show sample v 0 unitGr = 1 by
    rw [sample,unit_product]; exact measure_base 6 v,mul_one] at e
  rw [listWord,Universal.shift_eq]
  exact e

#check sample_Q
#check sample_word
#print axioms sample_Q
#print axioms sample_word
end H4.Stacks433.EulerGeometry.Lines.Rays
end
