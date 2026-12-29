import H4EulerSixAtlas
import H4EulerVanishing
import H4EulerTop
import H4BProjective

/-! # 六枠を選ぶ各段での Euler 式と切断作用

射影閉包のアフィン部分から次の段への滑らかさを得る。
整数群上の既存の Segre 作用と同じ切断・順像に補正を入れる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T05.OnFiber.Projective
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Six.Steps
open Compactification (projective affine over_stage)
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

/-- 各段は前の段の射影束の開部分である。 -/
theorem smooth_base (n : ℕ) (hn : n ≤ 6) :
    Smooth ((stage n hn).down ≫ₘ fieldMap) := by
  induction n with
  | zero =>
    change Smooth (𝟙 P ≫ₘ fieldMap)
    rw [Category.id_comp]
    exact Gr.smooth_fiber
  | succ n ih =>
    let i : I := ⟨n,by omega⟩
    let z := stage n (show n ≤ 6 by omega)
    have : Smooth (z.down ≫ₘ fieldMap) := ih _
    have : Smooth (projective (i:=i) z) := (Local.charts (i:=i) z hn).smooth
    have : Smooth (OnFiber.q i z) := by rw [← over_stage]; infer_instance
    change Smooth (((j i z ≫ₘ OnFiber.q i z) ≫ₘ z.down) ≫ₘ fieldMap)
    rw [Category.assoc]
    infer_instance

variable (i : I) (hi : i.val < 6)
abbrev base := Compactification.field i (stage i.val hi.le)
local instance smooth : Smooth (base i hi) := smooth_base _ _

def bundle : Source (base i hi) := by
  let z := stage i.val hi.le
  have : Smooth (projective (i:=i) z) := (Local.charts (i:=i) z hi).smooth
  have : GeometricallyIntegral (projective (i:=i) z) := (Local.charts (i:=i) z hi).integral
  exact {
    Y := Compactification.closure (i:=i) z
    f := projective (i:=i) z
    integral := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (projective (i:=i) z)
    qp := Compactification.qp_six i hi }

abbrev hyperplane : Line (bundle i hi).Y :=
  Work.T04.asLine (Compactification.O1 (i:=i) (stage i.val hi.le))

theorem atlas : Fiber.Charts (base i hi) (bundle i hi).f (frames (hyperplane i hi)) 6 :=
  Local.charts (i:=i) (stage i.val hi.le) hi

local instance : Smooth (bundle i hi).f := (atlas i hi).smooth
local instance : GeometricallyIntegral (bundle i hi).f := (atlas i hi).integral
local instance : QuasiCompact (base i hi) := base_compact (bundle i hi)
local instance : AlgebraicGeometry.IsNoetherian (bundle i hi).Y := source_noetherian _ (bundle i hi)

theorem first :
    B.EulerFirst (bundle i hi) (hyperplane i hi) 6
      (B.residue 2 (by decide) (fundamental (chernData (Cotangent.models (base i hi))) (bundle i hi)).2.1) :=
  source_first _ _ (atlas i hi) _

#print axioms smooth_base
#check first
#print axioms first

/-- 六段の生成証明で使う、補正前の整数係数の作用。 -/
abbrev geometry := sixGeometry face_cuts infinity_cuts i hi

private theorem hyper_eq :
    (geometry i hi).data.H = A3.hyper (bundle i hi) (hyperplane i hi) 0 := by
  have e : (geometry i hi).data.H =
      Compactification.hyperplane (i:=i) (stage i.val hi.le) (Compactification.qp_six i hi) := rfl
  rw [e,Compactification.hyperplane,A3.hyper_eq,c₁,hyperplane,Work.T04.first_asLine]

private theorem pull_eq : (geometry i hi).data.L = pullB (bundle i hi) 0 := by
  have : Smooth (projective (i:=i) (stage i.val hi.le)) := (atlas i hi).smooth
  have : GeometricallyIntegral (projective (i:=i) (stage i.val hi.le)) := (atlas i hi).integral
  apply ext_prime
  intro x
  change liftWhole (i:=i) (stage i.val hi.le) hi (geometry i hi).lift (prime 0 x) =
    flatPull (bundle i hi).f 0 (prime 0 x)
  rw [liftWhole,descend_prime,flatPull_prime]
  exact congrArg (prime 0) (whole_lift (i:=i) (stage i.val hi.le) hi x)

theorem integral_segre :
    (geometry i hi).data.S = A3.act (base i hi) 0
      (A4.segreSeries (bundle i hi) (hyperplane i hi) 6) := by
  funext n
  rw [A4.segre_act _ _ (Fiber.relative_dim _ _ (atlas i hi))]
  apply DFunLike.ext
  intro x
  change (geometry i hi).data.push
    (((geometry i hi).data.H ^ (6+n)) ((geometry i hi).data.L x)) = _
  rw [hyper_eq,pull_eq]
  rfl

/-- 元の六段と同じ整数作用を保った補正作用。 -/
def operators : Operators (B.canonical (base i hi)) (geometry i hi).data.S := by
  rw [integral_segre]
  exact projective_operators _ _ (atlas i hi)

theorem vanish (ls : List (Line (stage i.val hi.le).Y)) (d : ℤ) :
    integral (A6.charts (p:=base i hi)) d ⟨bundle i hi,ls.map (Line.pull (bundle i hi).f)⟩ = 0 := by
  let W : Source (base i hi) := baseSource (Compactification.qp_stage i.val hi.le)
  have c : Fiber.Charts (W.f ≫ₘ base i hi) (bundle i hi).f (frames (hyperplane i hi)) 6 := by
    change Fiber.Charts (𝟙 _ ≫ₘ base i hi) _ _ _
    rw [Category.id_comp]
    exact atlas i hi
  exact zero_of_over (A:=W) (Z:=bundle i hi) (bundle i hi).f
    (Category.comp_id _) (hyperplane i hi) c (by decide) (Cotangent.models (base i hi)) ls d

/-- 各段で 0, 1, 2 回の超平面切断の三成分はすべて零。 -/
theorem low {n : ℕ} (hn : n ≤ 2) : cuts (bundle i hi) (hyperplane i hi)
    (chernData (Cotangent.models (base i hi))) n = 0 := by
  have := H4.Generic.Cycles.Diagonal.noeth (base i hi)
  exact Hyperplane.below_zero _ _ (atlas i hi) _ (by omega)

theorem uncut : cuts (bundle i hi) (hyperplane i hi)
    (chernData (Cotangent.models (base i hi))) 0 = 0 :=
  low i hi (by decide)

/-- 六段すべてで、底の任意の補正類を 6 回未満で切って押せば v 倍に入る。 -/
theorem below {n : ℕ} (hn : n < 6) {d : ℤ} {z : Carrier (stage i.val hi.le).Y}
    (hz : z ∈ (corrected (B.canonical (base i hi))).M d) :
    cuts (bundle i hi) (hyperplane i hi) (chernData (Cotangent.models (base i hi))) n z ∈
      (corrected (B.canonical (base i hi))).multiples (d+n-6) := by
  exact below_multiple _ _ (atlas i hi) (Cotangent.models (base i hi)) hn hz

theorem top {d : ℤ} {z : Carrier (stage i.val hi.le).Y}
    (hz : z ∈ (corrected (B.canonical (base i hi))).M d) :
    cuts (bundle i hi) (hyperplane i hi) (chernData (Cotangent.models (base i hi))) 6 z - z ∈
      (corrected (B.canonical (base i hi))).multiples d := by
  have := H4.Generic.Cycles.Diagonal.noeth (base i hi)
  exact Hyperplane.top_multiple _ _ (atlas i hi) (Cotangent.models (base i hi)) hz

#print axioms top
#print axioms low
#print axioms below

#print axioms integral_segre
#check operators
#print axioms operators
#print axioms uncut
#check vanish
#print axioms vanish

end H4.Stacks433.Two.Six.Steps
end
