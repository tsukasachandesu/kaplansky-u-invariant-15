import H4EulerNaturality
import H4EulerClosure
import H4EulerRepresentatives

/-! # 有限個の代表と余次元 2 の四倍を通常の Gr に持ち上げる -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.IncidenceChart H4.Generic.Cycles.Diagonal
open H4.LM H4.Work.T05 H4.Work.T05.OnFiber H4.Work.T06
open H4.Stacks433.A3
namespace H4.Stacks433.Two.Universal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.B.TwoGeneration H4.Stacks433.Two.Euler
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := noeth Gr.scalar

theorem change_v (x : Carrier Gr.scheme) : change (C.v x) = vMap (change x) := by
  change (ρ 0,ρ ((-2 : ℤ) • x.1),ρ ((-2 : ℤ) • x.2.1)) =
    (0,(-2 : ℤ) • ρ x.1,(-2 : ℤ) • ρ x.2.1)
  rw [map_zero,map_zsmul,map_zsmul]

private theorem lower {A : AddSubgroup (Carrier Gr.fiber)} {d : ℤ}
    (h : A ≤ (C.M (d+3)).toAddSubgroup.map change) :
    A.map vMap ≤ (C.M d).toAddSubgroup.map change := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨x,hx,rfl⟩ := h ha
  exact ⟨_,C.v_mem d hx,change_v _⟩

theorem productsAt_lift (d : ℤ) :
    productsAt d ≤ (C.M d).toAddSubgroup.map change := by
  by_cases h : 0 ≤ d
  · lift d to ℕ using h
    rw [products_nat]
    exact products_lift d
  rw [productsAt,if_neg h]
  exact bot_le

theorem cutGroup_lift (d : ℤ) : cutGroup d ≤ (C.M d).toAddSubgroup.map change := by
  have e : productsAt (d+6) ≤ (C.M (d+3+3)).toAddSubgroup.map change := by
    rw [show d+3+3 = d+6 by omega]
    exact productsAt_lift _
  exact sup_le (productsAt_lift d) (lower (d:=d)
    (sup_le (productsAt_lift (d+3)) (lower (d:=d+3) e)))

#print axioms cutGroup_lift

/-- 有限個の代表で生成される部分は三成分とも同じ通常の Gr 上で作れる。 -/
theorem representatives_lift : representatives ≤ (C.M 2).toAddSubgroup.map change :=
  cutGroup_two ▸ cutGroup_lift 2

theorem pair_lifted : classQ U = lifted rootOperators IAS.model_qp [2] := by
  rw [pair_value,lift_pair]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  have w := (lifted_mem rootOperators IAS.model_qp [2] 2 (by decide) (by decide)).2
  rw [lift_pair] at w
  exact w.symm

theorem pair_in_representatives : classQ U ∈ representatives := by
  rw [pair_lifted]
  exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure (Set.mem_insert _ _))

theorem square_lifted : square = lifted rootOperators IAS.model_qp [1,1] := by
  rw [square_value,lift_square]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  have w := (lifted_mem rootOperators IAS.model_qp [1,1] 2 (by decide) (by decide)).2
  rw [lift_square] at w
  exact w.symm

theorem square_in_representatives : square ∈ representatives := by
  rw [square_lifted]
  exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem pair_lift : ∃ x ∈ C.M 2, change x = classQ U :=
  representatives_lift pair_in_representatives

theorem square_lift : ∃ x ∈ C.M 2, change x = square :=
  representatives_lift square_in_representatives

/-- 任意の余次元 2 の補正類は 4 倍すると通常の Gr から制限できる。 -/
theorem four_lift {x : Carrier Gr.fiber} (hx : x ∈ fiberGroup.M 2) :
    ∃ y ∈ C.M 2, change y = (4 : ℤ) • x :=
  representatives_lift (four_mem hx)

#print axioms pair_lifted
#print axioms square_lifted
#print axioms representatives_lift
#print axioms pair_lift
#print axioms square_lift
#check four_lift
#print axioms four_lift

end H4.Stacks433.Two.Universal
end
