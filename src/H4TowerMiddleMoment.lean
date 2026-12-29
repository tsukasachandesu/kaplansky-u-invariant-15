import H4TowerMiddleProduct
import H4EulerPolarSpace
import H4EulerChern
import H4TowerPerpTransport

/-! # 自明な射影空間束での係数の取り出し

負の超平面作用の冪を押すと相対次元と等しい項だけが残る。
六平面側の作用は固有順像と交換する。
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
set_option maxHeartbeats 680000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E]
open PointCut H4.Work.T06 H4.Stacks433.A3 H4.Stacks433.EulerGeometry.Projective
attribute [local instance] IndexDegree.model_proper
variable (f : K₀ →+* F)

open H4.Work.T17
namespace Middle
variable {k : Type} [Field k] {X : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] (q : QuasiProjective p) (r : ℕ)

abbrev space := Polar.ambient q r
abbrev axis : (space q r).Y ⟶ projectiveSpace k r := pullback.fst _ _
abbrev line := asLine (Hyperplane.bundle (axis q r))

theorem charts : Fiber.Charts p (space q r).f (Work.T06.frames (line q r)) r :=
  Polar.ambient_charts (IsPullback.of_hasPullback (projectiveMap k r) p)

instance : Smooth (space q r).f := (charts q r).smooth
instance : GeometricallyIntegral (space q r).f := (charts q r).integral

theorem moment [CharZero k] (n : ℕ) (x : CH X 0) :
    sendAt 0 (space q r) (((-c₁ (space q r) 0 (line q r))^n) (pullB (space q r) 0 x)) =
      if n = r then ((-1:ℤ)^r) • x else 0 := by
  have := source_noetherian p (space q r)
  have h (y : CH (space q r).Y 0) (m : ℕ) :
      ((-c₁ (space q r) 0 (line q r)) ^ m) y =
        ((-1:ℤ)^m) • ((c₁ (space q r) 0 (line q r) ^ m) y) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',pow_succ',mul_smul,neg_one_zsmul]
      change -(c₁ _ _ _ (((-c₁ _ _ _) ^ m) y)) = _
      rw [ih,map_zsmul]
      rfl
  rw [h,map_zsmul]
  by_cases hn : n ≤ r
  · have e := (charts q r).projection (space q r).qp 0 n hn x
    change _ • (momAt 0 (space q r) (line q r) n x) = _
    change momAt 0 (space q r) (line q r) n x = if n = r then x else 0 at e
    rw [e]
    split
    · subst n
      rfl
    · rw [smul_zero]
  · have hz : c₁ (space q r) 0 (line q r) ^ (r+1) = 0 :=
      Polar.family_zero (space q r).qp (std_regular (axis q r)) (std_spans _) 0
    rw [if_neg (by omega),← Nat.add_sub_of_le (show r+1 ≤ n by omega),pow_add
      (c₁ (space q r) 0 (line q r)),hz,zero_mul]
    simp

variable (W : Source (Family.proj f))

def sub (i : ℕ) : AddMonoid.End (CH W.Y 0) :=
  letI := charZero_stage f
  letI := source_noetherian (Family.proj f) W
  coeffs (crossed (bundle f) W) ((hyperplane f).pull (across (bundle f) W)) 0 5 i

theorem sub_push {i : ℕ} (hi : i ≤ 6) (x : CH W.Y 0) :
    sendAt 0 W (sub f W i x) = Two.Ground.U f i (sendAt 0 W x) := by
  have := charZero_stage f
  have := source_noetherian (Family.proj f) W
  let D := crossed (bundle f) W
  let l := (hyperplane f).pull (across (bundle f) W)
  have c := across_charts (bundle f) W (hyperplane f) (atlas f)
  rw [sub_quotient]
  refine Perp.inverse_natural (fun i => momAt 0 D l (5+i)) (op f)
    (DFunLike.ext _ _ (normalized_at 0 D l c.fibers).2)
    (by unfold op; rw [← quotientAt_integral,quotientAt_unit]) _ ?_ hi x
  intro j y
  rw [op,quotient_moments,A4.moments,A3.hyper_eq]
  exact moment_change_at 0 rfl (bundle f) D (hyperplane f)
    (Work.T03.descend _ W) (across_square (bundle f) W) (5+j) y

#print axioms moment
#print axioms sub_push
end Middle
end H4.Stacks433.EightNine
end
