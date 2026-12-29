import H4TowerNewtonRelations

/-! # 旗上の一次補正に必要な 64 整除性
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
set_option maxHeartbeats 720000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
open H4.Generic.Cycles.Low H4.LM.BaseChange H4.Tower.Newton
set_option synthInstance.maxHeartbeats 100000
variable (f : K₀ →+* F)
section
open scoped IsMulCommutative
/-- 通常の体上の作用で計算した入射の一次補正。 -/
def newtonNine := applyOp f (changeNine (elem f))

theorem degree_newton (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f)))
    (x : CH (model f) 0) :
    (64 : ℤ) ∣ degreeOn f (newtonNine f x) -
      (-3*Rational.numerator f [2,3,5,6,7] x + 3*Rational.numerator f [0,2,3,4,6,7] x) := by
  have e := H4.Tower.Newton.reduce (negligible f) (elem f) (raises f)
    (raises_two f) (raises_elem f) (negligible_six f)
    (last_three f idx 7 (Or.inl rfl)) (last_three f idx 8 (Or.inr rfl))
    (elem_stop f) (newton_square3 _ (elem_zero f) (elem_alt f)) (newton_square4 _ (elem_zero f) (elem_alt f))
    (newton_square5 _ (elem_stop f) (elem_alt f)) (newton_square6 _ (elem_stop f) (elem_alt f))
    (newton_square7 _ (elem_stop f) (elem_alt f)) (elem_pair f)
  have k := degree_mod (applyOp f) (degreeOn f) _ _ e x
  let A := elem f 3 * elem f 4 * elem f 6 * elem f 7 * elem f 8
  let B := elem f 1 * elem f 3 * elem f 4 * elem f 5 * elem f 7 * elem f 8
  have ev : applyOp f (-3*A + 3*B) x =
      (-3:ℤ) • applyList (Q f) [2,3,5,6,7] x + (3:ℤ) • applyList (Q f) [0,2,3,4,6,7] x := by
    rw [show -3*A + 3*B = (-3:ℤ) • A + (3:ℤ) • B by simp [zsmul_eq_mul],
      map_add,map_zsmul,map_zsmul]
    have ha : A = elem f 8 * elem f 7 * elem f 6 * elem f 4 * elem f 3 := by unfold A; ring
    have hb : B = elem f 8 * elem f 7 * elem f 5 * elem f 4 * elem f 3 * elem f 1 := by unfold B; ring
    rw [ha,hb]
    rfl
  change (64:ℤ) ∣ degreeOn f (newtonNine f x) - degreeOn f (applyOp f (-3*A + 3*B) x) at k
  rw [ev,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id] at k
  exact k

end

theorem newton_64 (idx : IndexBound F 3 (EvenAlg (Kap15.coeff f)))
    (x : CH (model f) 0)
    (two : (64:ℤ) ∣ Rational.numerator f [2,3,5,6,7] (TopNumbers.select f 5 x)) :
    (64:ℤ) ∣ degreeOn f (newtonNine f (TopNumbers.select f 5 x)) := by
  have five := five_index f idx x
  have e : 32 * Rational.measure f 5 x =
      Rational.numerator f [0,2,3,4,6,7] (TopNumbers.select f 5 x) := scaled_measure f 5 x
  have h := degree_newton f idx (TopNumbers.select f 5 x)
  omega

theorem path_bound {f : K₀ →+* F} {g : F →+* E} (hist : Reached F f)
    (path : ChartPath F E g [16,14,12,10]) :
    IndexBound E 3 (EvenAlg (Kap15.coeff (g.comp f))) :=
  flag_bound_of_reached hist path

theorem flag_index {f : K₀ →+* F} {t : Fin 16 → F}
    [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] (d : H4Index.Indices f t)
    (hist : Reached F f) :
    IndexBound d.L 3 (EvenAlg (Kap15.coeff (onFlag d))) :=
  path_bound hist d.kRun.path

theorem flag_newton {f : K₀ →+* F} {t : Fin 16 → F}
    [Fact (∀ x : Rat14 F, x^2 ≠ rad t + 0*x)] {d : H4Index.Indices f t} (l : d.LastChart)
    (hist : Reached F f) (x : CH (model (onFlag d)) 0) :
    (64:ℤ) ∣ degreeOn (onFlag d) (newtonNine (onFlag d) (TopNumbers.select (onFlag d) 5 x)) := by
  exact newton_64 (onFlag d) (flag_index d hist) x (numerator_two_64 l hist x)

#print axioms degree_newton
#print axioms flag_newton
end H4.Stacks433.EightNine
end
