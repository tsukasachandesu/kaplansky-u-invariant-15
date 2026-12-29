import H4EighthComparison
import H4EighthQuadric

/-! # 第 0 段の幾何条件を無限遠での一つの二次式に帰着する -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.Work.T04 H4.Work.T10.Family
open H4.Generic.IncidenceChart H4.Work.T05.OnFiber
open H4.Generic.Cycles.Diagonal H4.Work.T05.OnFiber.Projective
open H4.Stacks433.Eighth.Quadric
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

variable (τ : Symmetric.F →+* ℂ)
abbrev line := (Compactification.O1 (i:=0) firstStage).pull (up τ)
abbrev w : (line τ).Section := (Compactification.X0 (i:=0) firstStage).pull (up τ)

/-- 無限遠上の剰余体でのみ検査する。 -/
def SplitAtInfinity : Prop :=
  ∃ (u v : Fin 7 → (line τ).Section) (z : (line τ).Section),
    (∀ y, val (w τ) y = 0 → Quadric.dot u v y + val z y ^ 2 = 0) ∧
    ∀ y, val (w τ) y = 0 → AllZero u y → AllZero v y → val z y ≠ 0

private theorem reduce_power {Y : Scheme.{0}} [AlgebraicGeometry.IsNoetherian Y]
    {p : Y ⟶ Spec (.of ℂ)} [LocallyOfFiniteType p] (qp : H4.LM.QuasiProjective p)
    (L : Frames Y) (n : ℕ) (v : CH Y 0) :
    reduce 2 ((first L 0 qp ^ n) v) = (first L 2 qp ^ n) (reduce 2 v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change reduce 2 (first L 0 qp ((first L 0 qp ^ n) v)) =
      first L 2 qp ((first L 2 qp ^ n) (reduce 2 v))
    rw [first_reduce,ih]

theorem power_of_split (h : SplitAtInfinity τ) (v : CH (X τ) 0) :
    reduce 2 ((H τ ^ 8) v) = 0 := by
  haveI := noeth τ
  obtain ⟨a,b,z,eq,gen⟩ := h
  have vanish := cone_power (n:=6) (qp_field (totalSquare τ) qp₀) a b z (w τ) eq gen
  exact (reduce_power (qp_field (totalSquare τ) qp₀) (line τ) 8 v).trans
    (DFunLike.congr_fun vanish _)

theorem evenCut_of_split (h : SplitAtInfinity τ) : evenCut τ := by
  intro v
  have e := (power_of_split τ h v).trans (map_zero (reduce 2)).symm
  simpa only [map_zero] using Parity.mod_map (push τ) e

#print axioms power_of_split
#print axioms evenCut_of_split
end H4.Stacks433.Eighth.ComplexModel
end
