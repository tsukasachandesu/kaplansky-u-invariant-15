import H4EulerRankEight

/-!
# 二つの底の超平面と商直線から第 6 次の直交関係を得る

試験束の Chern 作用に現れる三つの直線束だけで証明する。
試験束から先へ移すときも、単射や分裂に関する条件は用いない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
open H4.Generic.Cycles.Frame H4.Work.T09 H4.Work.T09.Direct H4.Work.T17
open H4.Stacks433.Two H4.Stacks433.Two.Euler H4.Stacks433.Two.Universal
open H4.Work.FlagProbe.Plane H4.LM.Truncated
attribute [local instance] integral_model model_noetherian

section
variable {R : Type} [CommRing R] (h k d : R)

private def baseTerm (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n+1), Direct.wt n j • (h^(n-j) * k^j)

private def testTerm (n : ℕ) : R :=
  baseTerm h k (n+1) + d * baseTerm h k n

private theorem sixth :
    testTerm h k d 2 * testTerm h k d 2 =
    (2 : ℤ) • (testTerm h k d 5 - testTerm h k d 4 * testTerm h k d 0 +
      testTerm h k d 3 * testTerm h k d 1) := by
  norm_num [testTerm,baseTerm,Direct.wt,Finset.sum_range_succ,zsmul_eq_mul]
  ring

private theorem test_map {A : Type} [AddCommGroup A] (f : R →+* AddMonoid.End A) (n : ℕ) :
    f (testTerm h k d n) = testedC (f h) (f k) (f d) (n+1) := by
  simp only [testTerm,baseTerm,testedC,baseC,map_add,map_mul,map_sum,map_zsmul,map_pow]

end

open scoped IsMulCommutative

theorem tested_sixth {A : Type} [AddCommGroup A] (h k d : AddMonoid.End A)
    (hk : Commute h k) (hd : Commute h d) (kd : Commute k d) :
    let c := testedC h k d
    c 3 * c 3 = (2 : ℤ) • (c 6 - c 5 * c 1 + c 4 * c 2) := by
  let s : Set (AddMonoid.End A) := {h,k,d}
  let R := Subring.closure s
  have : IsMulCommutative R := Subring.isMulCommutative_closure (s:=s) (by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl)
    all_goals first | rfl | exact hk.eq | exact hk.symm.eq | exact hd.eq |
      exact hd.symm.eq | exact kd.eq | exact kd.symm.eq)
  let h' : R := ⟨h,Subring.subset_closure (s:=s) (by simp [s])⟩
  let k' : R := ⟨k,Subring.subset_closure (s:=s) (by simp [s])⟩
  let d' : R := ⟨d,Subring.subset_closure (s:=s) (by simp [s])⟩
  have e := congrArg R.subtype (sixth h' k' d')
  simp only [map_mul,map_zsmul,map_add,map_sub,test_map] at e
  exact e

/-- 表にない c²Q₃² を、表の 12, 15, 16 列だけで計算する。 -/
theorem trial_square {k : Type} [Field k] [Infinite k] {a b : ℕ}
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    {q : X ⟶ Spec (.of k)} [LocallyOfFiniteType q] (hq : H4.LM.QuasiProjective q)
    (π : X ⟶ H4.Work.FlagProbe.Plane.prod k a b) (L : Cycles.Frames X) (z : CH X 0) :
    let c := fiberC hq π L
    applyList c [0,0,2,2] z =
    (2 : ℤ) • (applyList c [0,0,5] z - applyList c [0,0,0,4] z +
      applyList c [0,0,1,3] z) := by
  let c := fiberC hq π L
  have e : c 3 * c 3 = (2 : ℤ) • (c 6 - c 5 * c 1 + c 4 * c 2) :=
    tested_sixth (h₁ hq π) (h₂ hq π) (first L 0 hq)
      (by unfold h₁ h₂; apply frames_commute)
      (by unfold h₁; apply frames_commute)
      (by unfold h₂; apply frames_commute)
  exact DFunLike.congr_fun e (c 1 (c 1 z))

#print axioms trial_square

end H4.Stacks433.Eighth.ComplexModel
end
