import H4EighthFiber
import H4EighthLine
import H4EighthInfinity
import H4Work05SpanCompare
import H4Work05SpanLocal

/-! # 六段の切断と第 8 列の偶性

主因子のノルムを相対射影 15 空間で適用する。六段の左逆と Euler 公式から
法 2 の核と境界の条件を得る。試験と比較する作用は第 0 段で固定する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

theorem Parity.tests_of_laws {u : Op P} (h : Laws u) : Parity.Tests u := by
  intro i hi
  let z := stage i.val hi.le
  obtain ⟨⟨r,inv⟩,top⟩ := h i hi
  constructor
  · intro d _ _ y _ hy
    have eq : r.comp (rankTotal (i:=i) z hi).pull = AddMonoidHom.id _ := ext_prime inv
    have e : r ((rankTotal (i:=i) z hi).pull y) = y := DFunLike.congr_fun eq y
    have zero := Parity.mod_map r (hy.trans (map_zero (reduce 2)).symm)
    rw [e,map_zero,map_zero] at zero
    rw [zero]
    exact AddSubgroup.zero_mem _
  · intro n _ x w
    have eq : Parity.push i z =
        (Parity.ambientPull i z hi).comp (rankSix (chern u) (codim i)) :=
      ext_prime (top_component (i:=i) z hi u top (tower h i.val hi.le))
    refine ⟨_,AddSubgroup.subset_closure (Word.mul (codim i) (codim_pos i) w),?_⟩
    exact congrArg (reduce 2) (DFunLike.congr_fun eq x).symm

namespace Projective

open Compactification (projective projective_flat projective_integral)

section
local instance firstFlat : Flat (projective (i:=0) firstStage) :=
  Compactification.Chart.flat (i:=0) (a:=start) firstStage (by decide)

local instance firstGI : GeometricallyIntegral (projective (i:=0) firstStage) :=
  Compactification.Chart.integral (i:=0) (a:=start) firstStage (by decide)

local instance stageFlat {i : I} {a : Level i.val} (z : StageOver a) :
    Flat (projective z) := projective_flat (i:=i) z

local instance stageGI {i : I} {a : Level i.val} (z : StageOver a) :
    GeometricallyIntegral (projective z) := projective_integral (i:=i) z

theorem projectionNormAt {i : I} {a : Level i.val} (z : StageOver a) :
    NormAt (i:=i) z :=
  H4.Work.T03.projection_norm (Compactification.field i z) 15

/-- 第 0 段の射影閉包だけで決まる作用。旗の選び方には依存しない。 -/
def sixChern : Op P :=
  H4.LM.Moments.chern (Infinity.series
    (liftWhole (i:=0) firstStage (by decide) (whole_kills (i:=0) firstStage (by decide)))
    (sixHyperplane 0 (by decide)) (down (i:=0) firstStage (projectionNormAt (i:=0) firstStage)))

def FaceSteps : Prop :=
  ∀ (i : I) (hi : i.val < 6) (x : (stage i.val hi.le).Y) d, d < i.val →
    (Compactification.O1 (i:=i) (stage i.val hi.le)).firstPrime 0
      (Compactification.Faces.point (i:=i) (stage i.val hi.le) x (d+1)) =
      prime 0 (Compactification.Faces.point (i:=i) (stage i.val hi.le) x d)

def InfinitySteps : Prop :=
  ∀ (i : I) (hi : i.val < 6) {D : Scheme.{0}} [IsIntegral D]
    (r : D ⟶ (stage i.val hi.le).Y) [IsClosedImmersion r],
    FiberSteps (i:=i) (stage i.val hi.le) hi r

/-- 六段の射影閉包で、法 2 に還元する前の切断と順像を保存する。 -/
def sixGeometry (faces : FaceSteps) (flag : InfinitySteps) (i : I) (hi : i.val < 6) :
    Geometry (i:=i) (stage i.val hi.le) hi :=
  from_hyperplane i hi (projectionNormAt (i:=i) _)
    (fun x d hd => (H4.Work.T04.first_prime _ _ _ _).trans (faces i hi x d hd))
    (fun r => slices_of_fiber (i:=i) _ hi r (Compactification.qp_six i hi) _ (flag i hi r))

theorem laws_of_cuts (faces : FaceSteps) (flag : InfinitySteps) : Laws sixChern := by
  let G := sixGeometry faces flag
  let D : Family := fun i hi => (G i hi).data
  have compare : Comparison D := comparison_of_hyperplane G (fun _ _ => rfl)
  exact laws D compare

theorem six_tests (faces : FaceSteps) (flag : InfinitySteps) : Parity.Tests sixChern :=
  Parity.tests_of_laws (laws_of_cuts faces flag)

end
#print axioms Parity.tests_of_laws
#print axioms projectionNormAt
#print axioms laws_of_cuts
#print axioms six_tests
end Projective
end H4.Work.T05.OnFiber

namespace H4.CommonField.Eighth.Sweeps
open Kap15 H4.Work.T05.OnFiber H4.Work.T05.OnFiber.Projective

/-- 一つの部分束と二つの切断条件から、次数 2, 5, 8 を同時に扱う。 -/
theorem LineStep.even_of_cuts
    {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E} (s : LineStep (chern sixChern) (fromGeneric τ 0) S)
    (faces : FaceSteps) (flag : InfinitySteps) : EvenReads S.moments.tests :=
  s.wordStep.even_of_parity (six_tests faces flag)

#print axioms LineStep.even_of_cuts
end H4.CommonField.Eighth.Sweeps
end
