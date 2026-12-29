import H4LinesGraph
import H4LinesIso
import H4EulerOrderedExpansion
import H4EulerIncidenceKernel

/-! # 通常の Gr から六直線の積へ三成分を同時に移す -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

open H4.Generic.IncidenceChart
namespace Rays
open H4.Work.T09.GrNumbers.Ordered

abbrev grGroup := corrected (H4.Stacks433.B.canonical Gr.structureMap)

theorem smooth_root (n : ℕ) : Smooth (root n) := by
  induction n with
  | zero => exact inferInstanceAs (Smooth (𝟙 Gr.scheme))
  | succ n ih =>
    have : Smooth (prev n) := inferInstanceAs (Smooth (crossed B (tower n)).f)
    change Smooth (prev n ≫ₘ root n)
    infer_instance

theorem smooth_span (A : Tuple 6) : Smooth (spanMap A) := by
  have := smooth_root 6
  rw [← base_eq]
  infer_instance

private theorem transport {Y : Scheme.{0}} [IsIntegral Y]
    {p q : Y ⟶ pt} [Smooth p] [Smooth q] (e : p = q) (d : ℤ) :
    (corrected (H4.Stacks433.B.canonical p)).M d =
    (corrected (H4.Stacks433.B.canonical q)).M d := by
  subst q
  rfl

instance noeth_tower (n : ℕ) : AlgebraicGeometry.IsNoetherian (tower n).Y :=
  source_noetherian _ (tower n)

def pull (m : ℤ) : (n : ℕ) → (CH Gr.scheme m →+ CH (tower n).Y m)
  | 0 => AddMonoidHom.id _
  | n+1 => (pullB (crossed B (tower n)) m).comp (pull m n)

theorem pull_mem (n : ℕ) {d : ℤ} {x : Carrier Gr.scheme} (hx : x ∈ grGroup.M d) :
    Work.T06.lift (pull 8 n) x ∈
      (corrected (H4.Stacks433.B.canonical (ground n))).M d := by
  induction n with
  | zero =>
    rw [transport (q:=Gr.structureMap) (over_rat _ _) d]
    exact hx
  | succ n ih =>
    have h := Spread.projective_pull (crossed B (tower n))
      (line.pull (across B (tower n))) (across_charts B (tower n) line Two.Universal.ray_charts) ih
    rw [transport (q:=(crossed B (tower n)).f ≫ₘ ground n) (over_rat _ _) d]
    exact h

/-- 六段の射影束を経て、独立な組の開部分に制限する。 -/
def spanPull (A : Tuple 6) (m : ℤ) : CH Gr.scheme m →+ CH (D A) m :=
  (openChow (inclusion A) m).comp (pull m 6)

theorem span_mem (A : Tuple 6) {d : ℤ} {x : Carrier Gr.scheme} (hx : x ∈ grGroup.M d) :
    Work.T06.lift (spanPull A 8) x ∈ (onD A).M d :=
  Spread.restrict_group (p:=ground 6) (q:=baseD A) (inclusion A) (over_rat _ _) (pull_mem 6 hx)

/-- 任意の補正類から積上の一意な補正類を得る。 -/
theorem to_product {x : Carrier Gr.scheme} (hx : x ∈ grGroup.M 2) :
    ∃! y : Carrier six.Y, y ∈ (classes six).M 2 ∧
      Work.T06.lift (openChow (j six) 8) y = Work.T06.lift (spanPull six 8) x :=
  six_lift (span_mem six hx)

open H4.Work.T10.Family Envelope.Incidence H4.LM.IAS H4.Generic.Cycles.Diagonal
local notation "ι₀" => RingHom.id Kap15.K₀

/-- 同じ核元の三つの成分を保ったまま、六直線の点上係数まで展開する。 -/
theorem kernel_expansion {x : Carrier (model ι₀)} (hx : x ∈ (Two.Ground.group ι₀).M 2)
    (hz : Initial.h 8 x.1 = 0) :
    ∃ y ∈ grGroup.M 2, fiberPull 8 y.1 = 0 ∧
      fiberPull 8 y.2.1 = Initial.h 8 x.2.1 ∧ fiberPull 8 y.2.2 = Initial.h 8 x.2.2 ∧
      ∃ z ∈ (classes six).M 2,
        Work.T06.lift (openChow (j six) 8) z = Work.T06.lift (spanPull six 8) y ∧
        ∃ p u w : Coeff, Records (n:=6) 2 z p u w := by
  obtain ⟨y,hy,a,b,c⟩ := Envelope.Incidence.kernel hx hz
  obtain ⟨z,⟨hz,eq⟩,_⟩ := to_product hy
  exact ⟨y,hy,a,b,c,z,hz,eq,six_expansion hz⟩

#check span_mem
#check to_product
#check kernel_expansion
#check smooth_span six
#print axioms smooth_span
#print axioms span_mem
#print axioms to_product
#print axioms kernel_expansion
end Rays
end H4.Stacks433.EulerGeometry.Lines
end
