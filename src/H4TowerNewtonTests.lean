import H4TowerEightNineEven
import H4TowerNewtonFilter
import H4EulerGroundEight
import H4EulerGroundBound
import H4EulerPolarWhitney

/-! # 分裂側での六個の二倍と基礎体での三個の高次 Chern 類
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.Rational H4.Stacks433.Two.Ground.TopNumbers
open H4.Work.T09 H4.Work.T09.Direct H4.FlagTests
namespace H4.Stacks433.EightNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
open H4.Generic.Cycles.Low H4.LM.BaseChange H4.Tower.Newton
variable (f : K₀ →+* F)
/-- 作用を掛ける前の体で作った可換環を使う。 -/
abbrev Ops : Subring (AddMonoid.End (CH (model f) 0)) := EulerGeometry.generated (op f) (op f)

instance commOps : IsMulCommutative (Ops f) :=
  generated_comm (op f) (op f) (TopNumbers.commute f) (TopNumbers.commute f) (TopNumbers.commute f)

abbrev elem : ℕ → Ops f := genLeft (op f) (op f)
abbrev applyOp : Ops f →+* AddMonoid.End (CH (model f) 0) := (Ops f).subtype
open scoped IsMulCommutative
abbrev negligible := tests (R:=↥(Ops f)) (applyOp f) (degreeOn f)

def powerOn (n : ℕ) (x : CH (model f) 0) : Prop :=
  ∃ z, baseRes f (Family.inclusion f) 0 x = (2:ℤ)^n • z

def raises : Set (Ops f) :=
  {a | ∀ n x, powerOn f n x → powerOn f (n+1) (applyOp f a x)}

theorem raises_two : (2 : Ops f) ∈ raises f := by
  rintro n x ⟨z,hz⟩
  refine ⟨z,?_⟩
  rw [map_ofNat,show (2 : AddMonoid.End (CH (model f) 0)) x = x + x by
    rw [← one_add_one_eq_two]; rfl,map_add,hz,pow_succ',mul_smul,two_zsmul]

theorem raises_elem (i : ℕ) (hi : 2 ≤ i) : elem f i ∈ raises f := by
  rintro n x ⟨z,hz⟩
  obtain ⟨w,hw⟩ := (reduce_exact 2 _).mp (split_even f i hi z)
  refine ⟨w,?_⟩
  change baseRes f (Family.inclusion f) 0 (Q f i x) = _
  rw [base_quotient,hz,map_zsmul,pow_succ,mul_smul]
  exact congrArg ((2:ℤ)^n • ·) hw

theorem negligible_six :
    ∀ x ∈ raises f, ∀ y ∈ raises f, ∀ z ∈ raises f, ∀ u ∈ raises f,
      ∀ v ∈ raises f, ∀ w ∈ raises f, x*y*z*u*v*w ∈ negligible f := by
  intro x hx y hy z hz u hu v hv w hw a
  have h : powerOn f 0 a := ⟨_, by rw [pow_zero,one_zsmul]⟩
  obtain ⟨b,hb⟩ := hx 5 _ (hy 4 _ (hz 3 _ (hu 2 _ (hv 1 _ (hw 0 _ h)))))
  rw [← degree_base f (Family.inclusion f)]
  change (64:ℤ) ∣ degreeOn _ (baseRes f (Family.inclusion f) 0
    (applyOp f x (applyOp f y (applyOp f z (applyOp f u (applyOp f v (applyOp f w a)))))))
  rw [hb,map_zsmul,zsmul_eq_mul,Int.cast_id]
  exact dvd_mul_right _ _

/-- 三個の高い Chern 類には、元の体の全ての入力で 32 整除性がある。
    さらに倍したものを法 64 で零とできる。 -/
theorem last_three (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f)))
    (i : ℕ) (hi : i = 7 ∨ i = 8) :
    2*(elem f 5*elem f 6*elem f i) ∈ negligible f := by
  intro z
  obtain ⟨K,_,b,hb,ev⟩ := retain f idx (by decide)
  have h (l : List ℕ) (h : available 5 l = 8) :
      (32:ℤ) ∣ Rational.numerator f l z := by
    rw [Rational.numerator,← degree_base f b,apply_base]
    obtain ⟨y,hy⟩ := available_factor (b.comp f) ev l (baseRes f b 0 z)
    rw [hy,h,map_zsmul,zsmul_eq_mul,Int.cast_id]
    exact mul_dvd_mul_left 8 (IndexDegree.model_degree _ _ hb y)
  rw [← one_add_one_eq_two,add_mul,one_mul,map_add]
  rcases hi with rfl | rfl
  · change (64:ℤ) ∣ degreeOn f (applyList (Q f) [6,5,4] z + applyList (Q f) [6,5,4] z)
    rw [map_add,← two_mul]
    exact mul_dvd_mul_left 2 (h [6,5,4] rfl)
  · change (64:ℤ) ∣ degreeOn f (applyList (Q f) [7,5,4] z + applyList (Q f) [7,5,4] z)
    rw [map_add,← two_mul]
    exact mul_dvd_mul_left 2 (h [7,5,4] rfl)

#print axioms raises_elem
#print axioms negligible_six
#print axioms last_three
end H4.Stacks433.EightNine
end
