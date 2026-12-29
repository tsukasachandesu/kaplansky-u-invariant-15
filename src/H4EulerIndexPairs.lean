import H4EulerIndexForm

/-!
# 双曲対と残余の対角式

全ての線形形式が消える点は、対角式の極形式の根基に入る。
これにより射影座標の同時非消滅を体拡大ごとに引き直せる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
open H4.Stacks433.Eighth.Quadric H4.Stacks433.Homogeneous
namespace H4.Stacks433.Two.Ground.Rational
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.Stacks433.Two.Ground.Split
attribute [local instance] noethStage stageIntegral rootsChar
variable {F K : Type} [Field F] [Field K]

open QuadraticMap
variable {n m : ℕ} {a : V → F}
structure Pairs (a : V → F) (m n : ℕ) where
  d : Fin (m+1) → F
  hd : ∀ i, d i ≠ 0
  z : Fin (m+1) → Lin F
  u : Fin n → Lin F
  v : Fin n → Lin F
  eqn : ∀ x : V → F, Diag a x = (∑ i, d i * z i x ^ 2) + ∑ j, u j x * v j x

variable (p : Pairs a m n) (b : F →+* K)
def Pairs.over : QuadraticForm K (V → K) :=
  (∑ i, b (p.d i) • QuadraticMap.linMulLin (extend b (p.z i)) (extend b (p.z i))) +
    ∑ j, QuadraticMap.linMulLin (extend b (p.u j)) (extend b (p.v j))

theorem Pairs.over_apply (x : V → K) :
    p.over b x = (∑ i, b (p.d i) * extend b (p.z i) x ^ 2) +
      ∑ j, extend b (p.u j) x * extend b (p.v j) x := by
  simp [Pairs.over,_root_.sq]

theorem Pairs.diagonal [CharZero K] :
    Diag (b ∘ a) = p.over b := by
  apply quad_ext b
  intro x
  have e : Diag (b ∘ a) (b ∘ x) = b (Diag a x) := by
    simp [Diag,weightedSumSquares_apply]
  rw [e,p.eqn,p.over_apply]
  simp only [map_sum,map_add,map_mul,map_pow,extend_map]

theorem Pairs.separate [CharZero K] (ha : ∀ i, a i ≠ 0) (x : V → K)
    (hz : ∀ i, extend b (p.z i) x = 0)
    (hu : ∀ i, extend b (p.u i) x = 0) (hv : ∀ i, extend b (p.v i) x = 0) : x = 0 := by
  have h := diagonal_nondegenerate (b ∘ a) (fun i =>
    (map_ne_zero_iff _ b.injective).mpr (ha i))
  apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (fun y z => (polar_comm (Diag (b ∘ a)) z y).trans)).mp (nondegenerate_polar_iff.mpr h) x
  intro y
  change polar (Diag (b ∘ a)) x y = 0
  rw [polar,p.diagonal b,p.over_apply,p.over_apply,p.over_apply]
  simp only [map_add,hz,hu,hv,zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero,
    Finset.sum_const_zero,sub_zero,sub_self]

#print axioms Pairs.diagonal
#print axioms Pairs.separate

end H4.Stacks433.Two.Ground.Rational
end
