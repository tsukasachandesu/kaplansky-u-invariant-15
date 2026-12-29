import H4SeedGrFiberCut

/-! # 無限遠の旗の構成を一般点上の切断に帰着する

最初の類は X₀ の因子から、作用は O(1) の引き戻しから作る。
残る五回の切断は一般ファイバーの六点でだけ比較すればよい。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber.Projective
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
open H4.Work.T05.Infinity
open Compactification (projective hyperplane)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {i : I} {a : Level i.val} (z : StageOver a) (hi : i.val < 6)
  {D : Scheme.{0}} [IsIntegral D] (r : D ⟶ z.Y) [IsClosedImmersion r]

def FiberSteps : Prop :=
  ∃ y : Fin 6 → H4.Generic.Cycles.fiber r (p z),
    Cells (H4.Generic.Cycles.fiber r (p z)) (Set.range y) 6 ∧
    cl 0 (restrict r (p z) (firstCycle z hi r)) = prime 0 (y 0) ∧
    (∀ j : Fin 5, (fiberLine z r).firstPrime 0 (y j.castSucc) = prime 0 (y j.succ)) ∧
    residueDegree (projective z) (atGeneric z r (y 5)) = 1

theorem slices_of_fiber (qp : H4.LM.QuasiProjective (Compactification.baseMapToField z))
    (kill : Kills (vertical z hi)) (h : FiberSteps z hi r) :
    ∃ s : Slices (edge z) (p z) (liftWhole z hi kill) (hyperplane z qp) r,
      residueDegree (projective z) (atGeneric z r (s.y 5)) = 1 := by
  obtain ⟨y,cells,first,step,last⟩ := h
  have gen : resCH r (p z) 0 (cl 0 (firstCycle z hi r)) = prime 0 (y 0) :=
    (resCH_mk r (p z) 0 _).trans first
  exact ⟨{
    y := y
    cells := cells
    α := cl 0 (firstCycle z hi r)
    cap := cutOver z r qp
    first := firstCycle_into z hi r qp kill
    generic := gen
    closed := cutOver_closed z r qp
    step := fun j v e => (cutOver_generic z r qp v _ e).trans (step j)
  },last⟩

#print axioms slices_of_fiber
end H4.Work.T05.OnFiber.Projective
end
