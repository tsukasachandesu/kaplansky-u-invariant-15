import H4EighthFaces
import H4EighthBoundary
import H4EighthGrading
import H4EighthSeries

/-! # 一般ファイバーの整数 Chow 群を射影閉包の順像で生成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open Compactification (closure projective affine)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000

theorem integral_laws : Laws sixChern := laws_of_cuts face_cuts infinity_cuts

theorem principal_six : PrincipalDescent :=
  fun i hi => (zero_descends_iff _ _).mpr (integral_laws i hi).1

theorem six_generated (n : ℕ) :
    degree P 0 n ≤ words (quotientChern (chern sixChern)) n :=
  generated integral_laws n

theorem six_initial :
    H4.LM.Truncated.Operators.InitialSpan (quotientChern (chern sixChern)) :=
  OnFiber.initial_span integral_laws

/-- 第 0 段で超平面を 6+n 回切ってから基底に戻す。 -/
abbrev firstGeometry : Geometry (i:=0) firstStage (by decide) :=
  sixGeometry face_cuts infinity_cuts 0 (by decide)

abbrev sixSegre : Op P := firstGeometry.data.S

private theorem divAt {i : I} {a : Level i.val} (z : StageOver a)
    (qp : H4.LM.QuasiProjective (Compactification.baseMapToField z)) [IsIntegral (closure z)] :
    Divisors (Compactification.hyperplane z qp) :=
  first_divisors qp (Compactification.O1 z)

private theorem firstDivisors : Divisors firstGeometry.H := by
  have : Flat (projective (i:=0) firstStage) :=
    Compactification.Chart.flat (i:=0) (a:=start) firstStage (by decide)
  have : GeometricallyIntegral (projective (i:=0) firstStage) :=
    Compactification.Chart.integral (i:=0) (a:=start) firstStage (by decide)
  have : IsIntegral (closure (i:=0) firstStage) :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (projective (i:=0) firstStage)
  have e : firstGeometry.H = Compactification.hyperplane (i:=0) firstStage
      (Compactification.qp_six 0 (by decide)) := rfl
  rw [e]
  exact divAt (i:=0) firstStage _

private theorem first_zero :
    ∀ v, openChow (affine (i:=0) firstStage) 0 (firstGeometry.H v) = 0 := by
  let j := affine (i:=0) firstStage
  suffices (openChow j 0).comp firstGeometry.H = 0 from fun v => DFunLike.congr_fun this v
  apply ext_prime
  intro y
  change openChow j 0 (firstGeometry.H (prime 0 y)) = 0
  by_cases h : y ∈ Set.range j
  · obtain ⟨c,_,e⟩ := Compactification.support (i:=0) firstStage
      (Compactification.qp_six 0 (by decide)) y h
    exact (congrArg (openChow j 0) e).trans (Compactification.remove_infinity (i:=0) firstStage c)
  · have sub : AddSubgroup.closure {u : CH (closure (i:=0) firstStage) 0 |
        ∃ t, t ≤ y ∧ (Order.height t).toNat + 1 = (Order.height y).toNat ∧ u = prime 0 t} ≤
        (openChow j 0).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨t,ht,_,rfl⟩
      refine openChow_boundary j 0 ?_
      rintro ⟨w,rfl⟩
      exact h (generalization_mem j ht)
    exact sub (firstDivisors y)

theorem six_chern_eq : chern sixChern = sixChern := by
  funext k
  apply ext_prime
  intro t
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (finite_height P t)
  have h : prime 0 t ∈ degree P 0 n := ⟨_,single_hom hn.symm,rfl⟩
  rw [chern,Weight.shift_apply _ _ _ h]
  exact projectCH_fix _ (firstGeometry.chern_degree firstDivisors k n h)

/-- 第 7・8 次を含む全次数で、商束の逆級数を超平面冪の順像と同定する。 -/
theorem quotient_eq_segre : quotientChern (chern sixChern) = sixSegre := by
  rw [six_chern_eq]
  exact firstGeometry.data.full_series first_zero

theorem segre_generated (n : ℕ) : degree P 0 n ≤ words sixSegre n :=
  by rw [← quotient_eq_segre]; exact six_generated n

#print axioms integral_laws
#print axioms principal_six
#print axioms six_generated
#print axioms six_initial
#print axioms six_chern_eq
#print axioms quotient_eq_segre
#print axioms segre_generated
end H4.Work.T05.OnFiber.Projective
end
