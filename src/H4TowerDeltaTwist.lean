import H4TowerDeltaPoint
import H4Work06ToddWhitney
import H4Work06ToddEvaluate

/-! # 旗上の二重切断で三成分の補正を計算する -/
noncomputable section
open Kap15 QuadraticMap Kap15.PfTenKNWittSplitting
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {F K : Type} [Field F] [Field K]

open AlgebraicGeometry CategoryTheory H4.LM H4.Generic.Cycles H4.Work.T04.Hyperplane
open H4.Work.FlagProbe.Plane
attribute [local instance] MvPolynomial.gradedAlgebra
open H4.Generic.Cycles.Product H4.LM.Truncated H4.Work
variable {X : Scheme.{0}}

/-- T06.thetaCap を源の選択に依存しない加法準同型で書く。 -/
def theta (b : AddMonoid.End (CH X 8)) : AddMonoid.End (Carrier X) :=
  AddMonoidHom.mk' (fun z =>
    (z.1,z.2.1 + (b^3) z.1,z.2.2 + (b^3) z.2.1 + (4 : ℕ) • (b^6) z.1))
    (by
      intro x y
      simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
      exact Prod.ext rfl (Prod.ext (by abel) (by abel)))

theorem theta_cap {P : Scheme.{0}} {p : P ⟶ Spec (.of K)} {W : Source p}
    (b : AddMonoid.End (CH W.Y 8)) (z : Carrier W.Y) :
    theta b z = T06.thetaCap (W:=W) b z := rfl

theorem corrected_line (b : AddMonoid.End (CH X 8)) (z : Carrier X) :
    T06.H b z = theta b (T06.lift b z) := rfl

def shift (z : Carrier X) : Carrier X := (0,z.1,z.2.1)

theorem theta_pow (b : AddMonoid.End (CH X 8)) (z : Carrier X)
    (h : (b^6) z.1 = 0) (n : ℕ) :
    (theta b ^ n) z = z + n • shift (T06.lift (b^3) z) := by
  let u := shift (T06.lift (b^3) z)
  have fixed : theta b u = u := by
    have e : (b^3) ((b^3) z.1) = 0 := by
      change (b^3 * b^3) z.1 = 0
      rw [← pow_add]
      exact h
    change ((0 : CH X 8), (b^3) z.1 + (b^3) 0,
      (b^3) z.2.1 + (b^3) ((b^3) z.1) + (4:ℕ) • (b^6) 0) = (0,(b^3) z.1,(b^3) z.2.1)
    rw [e,map_zero,map_zero,smul_zero,add_zero,add_zero,add_zero]
  have step : theta b z = z + u := by
    change (z.1,z.2.1 + (b^3) z.1,z.2.2 + (b^3) z.2.1 + (4 : ℕ) • (b^6) z.1) =
      (z.1 + 0,z.2.1 + (b^3) z.1,z.2.2 + (b^3) z.2.1)
    rw [h,smul_zero,add_zero,add_zero]
  change _ = z + n • u
  induction n with
  | zero => rw [zero_nsmul,add_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change theta b ((theta b ^ n) z) = _
    rw [ih,map_add,map_nsmul,fixed,step,add_smul,one_smul]
    abel

/-- 二次補正まで保つ。点の寄与は第一補正から第二補正にも移る。 -/
theorem eleven (b : AddMonoid.End (CH X 8)) (z : Carrier X)
    (h : (b^6) z.1 = 0) :
    (theta b ^ 11) ((2:ℤ) • z) =
    (2:ℤ) • (theta b ^ 12) z + timesV X (T06.lift (b^3) z) := by
  have e : timesV X (T06.lift (b^3) z) = (-2:ℤ) • shift (T06.lift (b^3) z) := by
    change ((0 : CH X 8), (-2:ℤ) • (b^3) z.1, (-2:ℤ) • (b^3) z.2.1) =
      (-2:ℤ) • ((0 : CH X 8),(b^3) z.1,(b^3) z.2.1)
    rw [Prod.smul_mk,Prod.smul_mk,smul_zero]
  rw [e,map_zsmul,theta_pow b z h,theta_pow b z h]
  abel

variable [Infinite K]
abbrev hyper8 (K : Type) [Field K] [Infinite K] :=
  T04.first (bundle (𝟙 (projectiveSpace K 4))) 8 (qp K 4)

theorem hyper_reduce (n : ℕ) (x : CH (projectiveSpace K 4) 0) :
    (hyper8 K ^ n) (reduce 8 x) = reduce 8 ((hyper K ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change hyper8 K ((hyper8 K ^ n) _) = reduce 8 (hyper K _)
    rw [ih]
    exact (T04.first_reduce (qp K 4) _ 8 _).symm

theorem corrected_cut (A : CutData (eta K 4))
    (hA : A.cycle = Finsupp.single (edge K 3) 2) :
    (theta (hyper8 K) ^ 11) (A.classOf 8,0,0) =
      (2:ℤ) • (theta (hyper8 K) ^ 12) (prime 8 (edge K 3),0,0) +
      timesV _ (prime 8 (face K 4 4),0,0) := by
  obtain ⟨cls,ep,_,end4,_⟩ := cut_point A hA
  let z : Carrier (projectiveSpace K 4) := (prime 8 (edge K 3),0,0)
  have hz : (A.classOf 8,(0:CH (projectiveSpace K 4) 8),(0:CH (projectiveSpace K 4) 8)) =
      (2:ℤ) • z := by
    rw [show A.classOf 8 = reduce 8 (A.classOf 0) from rfl,cls,map_zsmul]
    simp only [z,Prod.smul_mk,smul_zero]
    rfl
  have e : T06.lift (hyper8 K ^ 3) z = (prime 8 (face K 4 4),0,0) := by
    rw [T06.lift_apply]
    change ((hyper8 K ^ 3) (reduce 8 (prime 0 (edge K 3))), (hyper8 K ^ 3) 0,(hyper8 K ^ 3) 0) = _
    rw [hyper_reduce,ep,map_zero]
    rfl
  have h : (hyper8 K ^ 6) z.1 = 0 := by
    change (hyper8 K ^ (2+4)) (reduce 8 (prime 0 (edge K 3))) = 0
    rw [hyper_reduce,pow_add]
    change reduce 8 ((hyper K ^ 2) ((hyper K ^ 4) _)) = 0
    rw [end4,map_zero,map_zero]
  rw [hz,eleven _ z h,e]

#check corrected_cut
#print axioms theta_cap
#print axioms corrected_line
#print axioms theta_pow
#print axioms eleven
#print axioms hyper_reduce
#print axioms corrected_cut
end H4.Stacks433.TowerDelta
end
