import H4EulerRelation

/-!
# 射影束の Chern 級数と Stacks の次数別作用

整数 Chow 群への作用から次数別作用を復元し、幾何的に得た Euler 関係と
階数の上限を AxiomMath の `gradedRightInv` に戻す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low H4.LM
open H4.Work.T05.Infinity H4.Work.T06
open H4.Generic.Cycles.Diagonal
open H4.Work.FlagProbe
namespace H4.Stacks433.EulerGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Projective
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open A3 Stacks.Chow PowerSeries
variable {k : Type} [Field k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.IsNoetherian X]
    [QuasiCompact p]

theorem series_ext {a b : A3.Series p} {i : ℕ} (e : act p 0 a i = act p 0 b i) (d : ℤ) :
    a d i = b d i := by
  apply DFunLike.ext
  intro x
  apply A3.injective p _
  rw [← act_on,← act_on,e]

theorem ps_injective : Function.Injective (PS p 0) := by
  intro a b e
  funext d i
  have h := congrArg (coeff i) e
  rw [PS,PS,coeff_mk,coeff_mk] at h
  exact series_ext h d

variable [CharZero k] [IsIntegral X]
    (B : Source p) [Smooth B.f] [GeometricallyIntegral B.f] (l : Line B.Y)
    {r : ℕ} (c : Fiber.Charts p B.f (frames l) r)

/-- 一般の階数に対する幾何由来の次数別 Chern 作用。 -/
def classes (r : ℕ) : A3.Series p := gradedRightInv (A4.segreSeries B l r)

include c

theorem segre (m : ℤ) :
    act p m (A4.segreSeries B l r) = fun i => momAt m B l (r+i) := by
  funext i
  rw [A4.segre_act B l (Fiber.relative_dim B l c),A4.moments,hyper_eq]

theorem segre_constant (d : ℤ) :
    A4.segreSeries B l r d 0 = (1 : A3.Series p) d 0 := by
  apply series_ext
  rw [segre B l c,act_one_zero]
  exact DFunLike.ext _ _ (normalized_at 0 B l c.fibers).2

theorem segre_classes : A4.segreSeries B l r * classes B l r = 1 :=
  mul_gradedRightInv (segre_constant B l c)

theorem class_series (m : ℤ) :
    PS p m (classes B l r) = PowerSeries.mk (coeffs B l m r) := by
  let a := PowerSeries.mk (fun i => momAt m B l (r+i))
  have left : PowerSeries.mk (coeffs B l m r) * a = 1 := segre_inverse B l c m
  have right : a * PS p m (classes B l r) = 1 := by
    have eq : a = PS p m (A4.segreSeries B l r) := by rw [PS,segre B l c]
    rw [eq,← ps_mul,segre_classes B l c,ps_one]
  exact (left_inv_eq_right_inv left right).symm

theorem classes_act (m : ℤ) : act p m (classes B l r) = coeffs B l m r := by
  funext i
  have e := congrArg (coeff i) (class_series B l c m)
  rw [PS,coeff_mk,coeff_mk] at e
  exact e

theorem classes_segre : classes B l r * A4.segreSeries B l r = 1 := by
  apply ps_injective
  rw [ps_mul,ps_one,class_series B l c,PS,segre B l c]
  exact segre_inverse B l c 0

theorem classes_zero (d : ℤ) : classes B l r d 0 = (1 : A3.Series p) d 0 := by
  apply series_ext
  rw [classes_act B l c,act_one_zero]
  exact chern_zero _ (DFunLike.ext _ _ (normalized_at 0 B l c.fibers).2)

theorem classes_rank {n : ℕ} (hn : r+1 < n) (d : ℤ) : classes B l r d n = 0 := by
  have e : act p 0 (classes B l r) n = act p 0 0 n := by
    rw [classes_act B l c,rank B l c 0 hn,act_vanish p 0 0 n (fun _ => rfl)]
  exact series_ext e d

theorem classes_inverse : gradedRightInv (classes B l r) = A4.segreSeries B l r := by
  exact (left_inv_eq_right_inv (segre_classes B l c)
    (mul_gradedRightInv (classes_zero B l c))).symm

/-- 射影束の Chow 群上で、次数別の作用を任意の係数に落とした Euler 式。 -/
theorem graded_euler (m : ℤ) (x : CH X m) :
    ∑ j ∈ Finset.range (r+2), (c₁ B m l ^ (r+1-j))
      (pullB B m (act p m (classes B l r) j x)) = 0 := by
  rw [classes_act B l c]
  exact euler B l c m x

#print axioms classes_act
#print axioms classes_rank
#print axioms classes_inverse
#print axioms graded_euler

/-- 相対次元が 5 以下なら、六次での打ち切りは既に恒等的。 -/
theorem truncate (hr : r ≤ 5) : A3.six p (classes B l r) = classes B l r := by
  funext d i
  unfold A3.six
  split
  · subst i
    exact (classes_zero B l c d).symm
  split
  · rfl
  · exact (classes_rank B l c (by omega) d).symm

theorem inverse_six (hr : r ≤ 5) :
    gradedRightInv (A3.six p (classes B l r)) = A4.segreSeries B l r := by
  rw [truncate B l c hr,classes_inverse B l c]

omit c in
theorem graded_euler_six (atlas : Fiber.Charts p B.f (frames l) 5) :
    EulerSix B l (act p 0 (classes B l 5)) := by
  rw [classes_act B l atlas]
  exact euler_six B l atlas

omit c in
theorem graded_quotient (atlas : Fiber.Charts p B.f (frames l) 5) :
    quotientChern (act p 0 (classes B l 5)) = act p 0 (A4.segreSeries B l 5) := by
  rw [classes_act B l atlas,segre B l atlas,quotient_six B l atlas]

#print axioms inverse_six
#print axioms graded_euler_six
#print axioms graded_quotient

end Projective
end H4.Stacks433.EulerGeometry
end
