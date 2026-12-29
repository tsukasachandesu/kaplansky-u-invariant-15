import H4EulerIndexRows
import H4EulerAxisFamily

/-!
# 塔の各体で通常の交点次数を一つ測る

余次元 8 の類に Q₃ Q₄ Q₅ Q₆ Q₇ を作用させて次数を取る。
係数は整数のままにする。射影的な入射計算を分裂体で行い、次数だけを元の体へ戻す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
namespace H4.Stacks433.Two.Ground.Rational
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
attribute [local instance] noethStage stageIntegral rootsChar
variable {F K : Type} [Field F] [Field K]

open PointCut H4.Work.T09 Direct TopNumbers H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.Eighth.ComplexModel H4.Initial Kaplansky
variable {f : K₀ →+* F}
open H4.Work.T17 H4.FlagTests H4.Orthogonal H4.Orthogonal.BigCell
open H4.LM.BaseChange
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

def fiveDegree : CH (model f) 0 →+ ℤ :=
  (degreeOn f).comp (applyList (Q f) [2,3,4,5,6])

theorem five_base (b : F →+* K) (x : CH (model f) 0) :
    fiveDegree (b.comp f) (baseRes f b 0 x) = fiveDegree f x := by
  rw [fiveDegree,AddMonoidHom.comp_apply,← apply_base,degree_base]
  rfl

theorem five_times (x : CH (model f) 0) :
    fiveDegree f (Q f 8 x) = degreeOn f (six f x) := by
  let w := op f 7 * (op f 6 * (op f 5 * (op f 4 * op f 3)))
  have e : Commute w (op f 8) :=
    (TopNumbers.commute f 7 8).mul_left ((TopNumbers.commute f 6 8).mul_left
      ((TopNumbers.commute f 5 8).mul_left ((TopNumbers.commute f 4 8).mul_left
        (TopNumbers.commute f 3 8))))
  change degreeOn f ((w * op f 8) x) = _
  rw [e.eq]
  rfl

theorem five_incidence (v : V → F) (hv : v ≠ 0) (iso : Diag (coeff f) v = 0) :
    fiveDegree f (incidence f v) = 32 := by
  obtain ⟨e,h⟩ := aimed f v hv iso
  let g := (Family.inclusion f).comp f
  rw [← five_base f (Family.inclusion f),← restriction_base,restrict_incidence f v e h]
  have he : fiveDegree g (Q g 8 (basePoint g)) = 64 :=
    (five_times g (basePoint g)).trans (split_degree f)
  rw [AxisCut.family_chern f e,map_zsmul,zsmul_eq_mul,Int.cast_id] at he
  exact (show ∀ n : ℤ, 2 * n = 64 → n = 32 by omega) _ he

#print axioms five_base
#print axioms five_times
#print axioms five_incidence

theorem five_eighth :
    fiveDegree f (Q f 8 (basePoint f)) = 64 := by
  have := charZero_stage f
  let b := Family.inclusion f
  have unit : baseRes f b 0 (basePoint f) = basePoint (b.comp f) :=
    field_unit (model_square f b rfl) 0
  rw [← five_base f b,base_quotient,unit,five_times]
  exact split_degree f

theorem five_division (hd : NoZeroDivisors (EvenAlg (coeff f))) (x : CH (model f) 0) :
    (64 : ℤ) ∣ fiveDegree f x := by
  have := charZero_stage f
  obtain ⟨hf, hr, _⟩ := Kap15.Index.cliffordEven_finrank_and_center (n:=7) (coeff f) (coeff_ne f)
  have : Nontrivial (EvenAlg (coeff f)) :=
    Module.nontrivial_of_finrank_pos (R:=F) (by rw [hr]; positivity)
  have hi : IndexBound F 7 (EvenAlg (coeff f)) := .division (le_refl 7) hr
  exact IndexDegree.model_degree f _ hi (applyList (Q f) [2,3,4,5,6] x)

theorem five_initial (x : CH (model (RingHom.id K₀)) 0) :
    (64 : ℤ) ∣ fiveDegree (RingHom.id K₀) x :=
  five_division (RingHom.id K₀) (Kap15.Seed.generic_even_division 15) x
theorem five_tower (hist : Reached F f) (x : CH (model f) 0) :
    (32 : ℤ) ∣ fiveDegree f x := by
  have := charZero_stage f
  exact IndexDegree.model_degree f _ ((index_tower hist).bound (coeff_ne f))
    (applyList (Q f) [2,3,4,5,6] x)

#print axioms five_eighth
#print axioms five_division
#print axioms five_initial
#print axioms five_tower

end H4.Stacks433.Two.Ground.Rational
end
