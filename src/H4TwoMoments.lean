import H4TwoIntegral

/-! # 一因子の切断の一次・二次補正を一般ファイバー上で計算する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Corrected H4.LM.Truncated H4.Work.T06
open H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two.Cuts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

/-- n 回の同じ切断で、二次の寄与は 4n 個の項と二つの一次項の積。 -/
theorem cut_power {Y : Scheme.{0}} (b : AddMonoid.End (CH Y 8)) (n : ℕ) (z : Carrier Y) :
    (H b ^ n) z =
      ((b^n) z.1,
       (b^n) z.2.1 + n • (b^(n+3)) z.1,
       (b^n) z.2.2 + n • (b^(n+3)) z.2.1 + (4*n+n.choose 2) • (b^(n+6)) z.1) := by
  have comp (k m : ℕ) (y : CH Y 8) : (b^k) ((b^m) y) = (b^(k+m)) y := by
    rw [pow_add]; rfl
  have step_pow (m : ℕ) (y : CH Y 8) : b ((b^m) y) = (b^(m+1)) y := by
    rw [pow_succ']; rfl
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change H b ((H b ^ n) z) = _
    have hstep (w : Carrier Y) : H b w =
        (b w.1,b w.2.1 + (b^4) w.1,b w.2.2 + (b^4) w.2.1 + (4 : ℕ) • (b^7) w.1) := rfl
    rw [ih,hstep]
    have count : 4*(n+1)+(n+1).choose 2 = (4*n+n.choose 2)+n+4 := by
      rw [Nat.choose_succ_succ n 1,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
      omega
    simp only [map_add,map_nsmul,step_pow,comp,count,
      show n+3+1 = n+1+3 by omega,show 4+n = n+1+3 by omega,
      show n+6+1 = n+1+6 by omega,show 4+(n+3) = n+1+6 by omega,
      show 7+n = n+1+6 by omega,Prod.mk.injEq,true_and]
    constructor
    · rw [add_smul,one_smul,add_assoc]
    · simp only [add_smul,one_smul]
      abel

private abbrev W := totalSpace Six.space unit.src
private abbrev hyper := c₁ W 8 (Six.line.pull (pullback.snd unit.src.f Six.space.f))
private abbrev geom := A3.chernData D5.genericModels

/-- 仮想接束の補正だけを残し、超平面には通常の第一 Chern 作用を使う。 -/
def tangent (i : ℕ) : Carrier Gr.fiber :=
  send geom W (lift (hyper ^ (6+i)) (fundamental geom W))

theorem singleton (i : ℕ) :
    correctedWord [i] =
      ((tangent i).1,
       (tangent i).2.1 + (6+i) • (tangent (i+3)).1,
       (tangent i).2.2 + (6+i) • (tangent (i+3)).2.1 +
         (4*(6+i)+(6+i).choose 2) • (tangent (i+6)).1) := by
  have e : act W (addLines unit.src unit.lines i) = H hyper ^ (6+i) := by
    change act W (List.replicate (6+i) (Six.line.pull (pullback.snd unit.src.f Six.space.f))
      ++ []) = _
    rw [List.append_nil,act,List.map_replicate,List.prod_replicate]
  change send geom W (act W (addLines unit.src unit.lines i) (fundamental geom W)) = _
  rw [e,cut_power]
  simp only [tangent,send,lift_apply,map_add,map_nsmul,Nat.add_assoc]

theorem tangent_head (i : ℕ) (hi : 0 < i) :
    (tangent i).1 = reduce 8 (fiberWord [i]) := by
  have h := (correctedWord_spec [i] (by simpa using hi)).2
  rw [singleton] at h
  exact h

/-- 八回の超平面切断は一次補正を変えず、二次補正に 4 Q₈ を加える。 -/
theorem q2_terms :
    correctedWord [2] = (q2,(tangent 2).2.1,
      (tangent 2).2.2 + (4 : ℤ) • reduce 8 (fiberWord [8])) := by
  have kill (a : CH Gr.fiber 8) : (8 : ℕ) • a = 0 := by
    rw [← natCast_zsmul]; exact multiple_zero 8 a
  have sixty (a : CH Gr.fiber 8) : (60 : ℕ) • a = (4 : ℤ) • a := by
    rw [show (60 : ℕ) = 7*8+4 by decide,add_smul,mul_smul,kill,smul_zero,zero_add]
    exact (natCast_zsmul a 4).symm
  rw [singleton,tangent_head 2 (by decide),show 6+2 = 8 by decide,kill,kill,
    show 4*8+Nat.choose 8 2 = 60 by decide,sixty,
    tangent_head 8 (by decide),add_zero,add_zero]
  rfl

/-- 十一回の超平面切断による一次項は法 2 で Q₈ 一つだけ。 -/
theorem q5_linear :
    B.residue 2 (by decide) (correctedWord [5]).2.1 =
      B.residue 2 (by decide) (tangent 5).2.1 + reduce 2 (fiberWord [8]) := by
  have odd (a : CH Gr.fiber 2) : (11 : ℕ) • a = a := by
    have h : (2 : ℕ) • a = 0 := by rw [← natCast_zsmul]; exact multiple_zero 2 a
    rw [show (11 : ℕ) = 5*2+1 by decide,add_smul,mul_smul,h,smul_zero,zero_add,one_smul]
  rw [singleton]
  change B.residue 2 (by decide) ((tangent 5).2.1 + (11 : ℕ) • (tangent 8).1) = _
  rw [map_add,map_nsmul,odd,tangent_head 8 (by decide),B.residue_reduce]

private abbrev plane := totalSpace Six.space W
private abbrev left := c₁ plane 8
  ((Six.line.pull (pullback.snd unit.src.f Six.space.f)).pull (pullback.fst W.f Six.space.f))
private abbrev right := c₁ plane 8 (Six.line.pull (pullback.snd W.f Six.space.f))

def tangentPair (i j : ℕ) : Carrier Gr.fiber :=
  send geom plane (lift (right ^ (6+j)) (lift (left ^ (6+i)) (fundamental geom plane)))

private theorem pair_cut (i j : ℕ) :
    correctedWord [i,j] = send geom plane ((H right ^ (6+j))
      ((H left ^ (6+i)) (fundamental geom plane))) := by
  have e : act plane (addLines W (addLines unit.src unit.lines i) j) =
      H right ^ (6+j) * H left ^ (6+i) := by
    simp only [addLines,unit,List.map_nil,List.append_nil,List.map_replicate,act,
      List.map_append,List.prod_append,List.prod_replicate]
    rfl
  change send geom plane (act plane (addLines W (addLines unit.src unit.lines i) j)
    (fundamental geom plane)) = _
  rw [e]
  rfl

private theorem pair_head (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (tangentPair i j).1 = reduce 8 (fiberWord [i,j]) := by
  have h := (correctedWord_spec [i,j] (by simp [hi,hj])).2
  rw [pair_cut,cut_power,cut_power] at h
  exact h

private theorem seven_steps {Y : Scheme.{0}} (b : AddMonoid.End (CH Y 8)) (z : Carrier Y) :
    (H b ^ 7) z = ((b^7) z.1, (b^7) z.2.1 - (b^10) z.1,
      (b^7) z.2.2 - (b^10) z.2.1 + (b^13) z.1) := by
  have seven (a : CH Y 8) : (7 : ℕ) • a = -a := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul,← natCast_zsmul]
    exact multiple_zero 8 _
  have sq (a : CH Y 8) : (49 : ℕ) • a = a := by
    rw [show (49 : ℕ) = 7*7 by decide,mul_smul,seven,seven,neg_neg]
  rw [cut_power,show 4 * 7 + Nat.choose 7 2 = 49 by decide,sq,seven,seven]
  simp only [sub_eq_add_neg]

private theorem double_cut {Y Z : Scheme.{0}} (p : CH Y 8 →+ CH Z 8)
    (u w : AddMonoid.End (CH Y 8)) (z : Carrier Y) :
    let t := fun i j : ℕ => lift p (lift (w^j) (lift (u^i) z))
    lift p ((H w ^ 7) ((H u ^ 7) z)) =
      ((t 7 7).1, (t 7 7).2.1 - (t 10 7).1 - (t 7 10).1,
       (t 7 7).2.2 - (t 10 7).2.1 + (t 13 7).1 -
        ((t 7 10).2.1 - (t 10 10).1) + (t 7 13).1) := by
  dsimp only
  rw [seven_steps,seven_steps]
  simp only [lift_apply,map_add,map_sub]

private theorem pair_seven :
    correctedWord [1,1] =
      ((tangentPair 1 1).1,
       (tangentPair 1 1).2.1 - (tangentPair 4 1).1 - (tangentPair 1 4).1,
       (tangentPair 1 1).2.2 - (tangentPair 4 1).2.1 + (tangentPair 7 1).1 -
        ((tangentPair 1 4).2.1 - (tangentPair 4 4).1) + (tangentPair 1 7).1) := by
  rw [pair_cut]
  simp only [tangentPair,send,Nat.reduceAdd]
  exact double_cut _ left right _

/-- 二つの因子で各七回切る。一次どうしを掛けた項が Q₄² に寄与する。 -/
theorem q11_terms :
    correctedWord [1,1] =
      (q11,
       (tangentPair 1 1).2.1 - (2 : ℤ) • reduce 8 (fiberWord [1,4]),
       (tangentPair 1 1).2.2 - (tangentPair 4 1).2.1 - (tangentPair 1 4).2.1 +
        (2 : ℤ) • reduce 8 (fiberWord [1,7]) + reduce 8 (fiberWord [4,4])) := by
  have swap4 : reduce 8 (fiberWord [4,1]) = reduce 8 (fiberWord [1,4]) :=
    congrArg (reduce 8) (quotient_commute 1 4 (prime 0 (genericPoint Gr.fiber)))
  have swap7 : reduce 8 (fiberWord [7,1]) = reduce 8 (fiberWord [1,7]) :=
    congrArg (reduce 8) (quotient_commute 1 7 (prime 0 (genericPoint Gr.fiber)))
  have lin (a b : CH Gr.fiber 8) : a - b - b = a - (2 : ℤ) • b := by abel
  have quad (a b c d e : CH Gr.fiber 8) :
      a - b + d - (c - e) + d = a - b - c + (2 : ℤ) • d + e := by abel
  rw [pair_seven,pair_head 1 1 (by decide) (by decide),pair_head 4 1 (by decide) (by decide),
    pair_head 1 4 (by decide) (by decide),pair_head 4 4 (by decide) (by decide),
    pair_head 7 1 (by decide) (by decide),pair_head 1 7 (by decide) (by decide),swap4,swap7,
    lin,quad]
  rfl

#check q11_terms
#check q2_terms
#check q5_linear
#print axioms cut_power
#print axioms singleton
#print axioms q11_terms
#print axioms q2_terms
#print axioms q5_linear
end H4.Stacks433.Two.Cuts
end
