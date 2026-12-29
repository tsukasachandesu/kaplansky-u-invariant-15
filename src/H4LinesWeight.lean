import H4EulerOrderedCoordinate
import H4EulerGroundFiber

/-! # 射影空間の積の整数 Chow 類を有理数の重みで評価する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Low
open H4.LM H4.LM.Segre H4.LM.Truncated H4.Work.T06
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
namespace H4.Stacks433.EulerGeometry.Lines
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

open H4.Work.T04.Hyperplane H4.Work.T05.OnFiber H4.FlagTests
variable {n : ℕ} (A : Tuple n)

/-- 重みを指定した因子の超平面。 -/
abbrev axis (i : Fin n) := Work.T04.first (bundle (A.proj i)) 0 A.qp

local instance ambient_noeth : AlgebraicGeometry.IsNoetherian (ambient A).Y := source_noetherian _ _

theorem axis_head : axis (more A) 0 = hOp A 0 :=
  (Work.T04.first_asLine (bundle (head A)) (ambient A).qp 0).symm

theorem axis_tail (i : Fin n) : axis (more A) i.succ =
    c₁ (ambient A) 0 ((Work.T04.asLine (bundle (A.proj i))).pull (tail A)) := by
  have := source_noetherian _ (ambient A)
  change Work.T04.first (bundle (tail A ≫ₘ A.proj i)) 0 (ambient A).qp = _
  rw [← Compactification.bundle_pull]
  apply ext_prime
  intro x
  unfold c₁ Work.T06.first
  rw [Work.T04.first_prime,Work.T04.first_prime]
  refine Frames.firstPrime_invariant _ ⟨fun _ => 1,?_⟩ _ _
  intro y z h
  rw [Two.Ground.ratio_pull,Units.val_one,Units.val_one,map_one,mul_one]

theorem pick_tail (i : Fin n) (r : ℕ) (x : CH (more A).Y 0) :
    pick A 0 r (axis (more A) i.succ x) = axis A i (pick A 0 r x) := by
  have := source_noetherian _ (ambient A)
  rw [axis_tail]
  let g := c₁ (ambient A) 0 ((Work.T04.asLine (bundle (A.proj i))).pull (tail A))
  have h : Commute (hOp A 0) g := Work.T06.first_commute (ambient A).qp 0 _ _
  change sendAt 0 (ambient A) (((hOp A 0 ^ (14-r)) * g) x) = _
  rw [(h.pow_left _).eq]
  have e := send_power 0 (ambient A) A.qp (Work.T04.asLine (bundle (A.proj i))) 1
    ((hOp A 0 ^ (14-r)) x)
  rw [pow_one,pow_one,Work.T04.first_asLine] at e
  exact e

theorem pick_head (r : ℕ) (hr : r < 14) (x : CH (more A).Y 0) :
    pick A 0 (r+1) (axis (more A) 0 x) = pick A 0 r x := by
  rw [axis_head]
  change sendAt 0 (ambient A) (((hOp A 0 ^ (14-(r+1))) * hOp A 0) x) = _
  rw [← pow_succ, show 14-(r+1)+1 = 14-r by omega]
  rfl

theorem pick_head_zero (x : CH (more A).Y 0) :
    pick A 0 0 (axis (more A) 0 x) = 0 := by
  rw [axis_head]
  change sendAt 0 (ambient A) (((hOp A 0 ^ 14) * hOp A 0) x) = _
  rw [← pow_succ,vanish_fifteen]
  exact map_zero _

/-- 総次数 d 以下の項だけを測る。各指数は 14 を超えない範囲で使う。 -/
def measure : (n : ℕ) → (Fin n → ℚ) → ℕ → (CH (spaces n).Y 0 →+ ℚ)
  | 0, _, _ => (Int.castRingHom ℚ).toAddMonoidHom.comp (genericCoeff pt)
  | n+1, v, d => ∑ r ∈ Finset.range (d+1), (v 0 ^ r) •
      ((measure n (fun i => v i.succ) (d-r)).comp (pick (spaces n) 0 r))

theorem measure_succ (v : Fin (n+1) → ℚ) (d : ℕ) (x : CH (spaces (n+1)).Y 0) :
    measure (n+1) v d x = ∑ r ∈ Finset.range (d+1),
      v 0 ^ r * measure n (fun i => v i.succ) (d-r) (pick (spaces n) 0 r x) := by
  rw [measure,AddMonoidHom.finsetSum_apply]
  rfl

#print axioms pick_tail
#print axioms measure_succ
end H4.Stacks433.EulerGeometry.Lines
end
