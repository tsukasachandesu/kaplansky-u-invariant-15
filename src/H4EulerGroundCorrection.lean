import H4EulerGroundFirst
import H4EulerGroundOne

/-!
# 分裂先の Cᵢ の一次係数を 2 で割った値の偶奇

標数 2 の商束の作用から計算する。通常類に対する作用だけを使い、
分裂先の Chow 群上に乗法を仮定しない。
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
set_option maxHeartbeats 320000

attribute [local instance] noethStage stageIntegral rootsChar

section
variable {X : Scheme.{0}}

theorem even_bit (x : CH X 2) (n : ℕ) :
    n • x - x = if n % 2 = 0 then x else 0 := by
  have t : (2 : ℕ) • x = 0 := by rw [← natCast_zsmul]; exact multiple_zero 2 x
  have e : n • x = (n % 2) • x := by
    conv => lhs; rw [← Nat.mod_add_div n 2]
    rw [add_smul,Nat.mul_comm,mul_smul,t,smul_zero,add_zero]
  rw [e]
  split
  · rename_i h
    rw [h,zero_nsmul,zero_sub]
    exact neg_eq_of_add_eq_zero_left (by rw [← two_nsmul,t])
  · rename_i h
    rw [show n%2 = 1 by omega,one_smul,sub_self]

def highParity (c : AddMonoid.End (CH X 2)) (e : ℕ → CH X 2) (i : ℕ) : CH X 2 :=
  (c^3) (e i) + (c^2) (e (i+1)) + c (e (i+2)) + if i%2 = 0 then e (i+3) else 0

theorem first_bit (a : ℕ → AddMonoid.End (CH X 2)) (h : ∀ j, 2 ≤ j → a j = 0)
    (e : ℕ → CH X 2) (i : ℕ) :
    firstTerm a e i - e (i+3) = highParity (a 1) e i := by
  have t (x : CH X 2) : (3 : ℕ) • x = x := by
    rw [show (3:ℕ) = 2+1 by decide,add_smul,← natCast_zsmul,multiple_zero,zero_add,one_smul]
  have e₃ : Todd.t a = -(a 1 ^ 3) := by
    norm_num [Todd.t,Todd.s3,h 2 (by decide),h 3 (by decide)]
  rw [firstTerm,e₃,AddMonoidHom.neg_apply,neg_neg,t,t,h 2 (by decide),
    AddMonoidHom.zero_apply,smul_zero,sub_zero,highParity,← even_bit]
  change _ = (a 1 ^ 3) (e i) + a 1 (a 1 (e (i+1))) + a 1 (e (i+2)) +
    (i • e (i+3) - e (i+3))
  abel
end

variable {F : Type} [Field F] (f : K₀ →+* F)

theorem first_parity (w : Halves f) (h : ∀ j, 2 ≤ j → q f j = 0) (i : ℕ) :
    reduce 2 (halfFirst f w i) =
      highParity (q f 1) (fun j => reduce 2 (ordinary f w j)) i := by
  rw [halfFirst,map_sub,first_move (reduce 2) (Ground.action f) (q f) (q_reduce f)]
  exact first_bit _ h _ i

theorem split_correction (i : ℕ) (hi : 2 ≤ i) :
    let g := (Family.inclusion f).comp f
    let u := halfFirst g (finiteHalves f) i
    (splitOp f (5+i) (unitClass g)).2.1 = (2 : ℤ) • reduce 8 u ∧
      reduce 2 u = highParity (q g 1) (fun j => reduce 2 (splitClass f j)) i :=
  ⟨cut_first _ (finiteHalves f) i hi,first_parity _ (finiteHalves f) (split_high f) i⟩

theorem closed_correction [IsAlgClosed F] (i : ℕ) (hi : 2 ≤ i) :
    let u := halfFirst f (closedHalves f) i
    (sectionOp f (5+i) (unitClass f)).2.1 = (2 : ℤ) • reduce 8 u ∧
      reduce 2 u = highParity (q f 1) (fun j => reduce 2 (ordinary f (closedHalves f) j)) i :=
  ⟨cut_first f (closedHalves f) i hi,first_parity f (closedHalves f) (closed_high f) i⟩

#print axioms split_correction
#print axioms closed_correction

end H4.Stacks433.Two.Ground.Split
end
