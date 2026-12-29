import H4EulerTopWords
import H4FlagMomentDegrees

/-!
# 20 列に対する相補積

添字は Direct.factors と同じく Chern 類の番号から 1 を引いてある。
係数は商束の積を整数の交点数表で読んでから両側の倍数で割る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15 Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Work.T04 H4.Work.T05 H4.Work.T10 H4.Work.T10.Family H4.LM H4.LM.Bertini
open H4.Stacks433.EulerGeometry H4.Stacks433.Two.Ground
namespace H4.Stacks433.Two.Ground.TopNumbers
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

attribute [local instance] noethStage stageIntegral rootsChar
open PointCut H4.Stacks433.Two.Ground.Split
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Low H4.Work.T09 H4.Work.T09.Direct
open H4.Work.T05.Weight H4.Generic.Cycles.Diagonal H4.LM.Truncated
variable {F : Type} [Field F] (f : K₀ →+* F)

def dualFactors : Fin 20 → List ℕ :=
  ![[1,2,4,5,6,7],[0,3,4,5,6,7],
    [2,3,5,6,7],[1,4,5,6,7],[1,2,3,4,5,7],[0,2,3,4,6,7],[0,1,3,5,6,7],[0,0,4,5,6,7],
    [3,5,6,7],[2,3,4,5,6],[1,3,4,5,7],[1,2,4,6,7],[0,3,4,6,7],[0,2,5,6,7],
    [0,1,3,4,5,6],[0,1,2,4,5,7],[0,1,2,3,6,7],[0,0,3,4,5,7],[0,0,2,4,6,7],[0,0,1,5,6,7]]

def atom : ℕ → Expo
  | 0 => ⟨1,0,0,0,0,0,0,0⟩
  | 1 => ⟨0,1,0,0,0,0,0,0⟩
  | 2 => ⟨0,0,1,0,0,0,0,0⟩
  | 3 => ⟨0,0,0,1,0,0,0,0⟩
  | 4 => ⟨0,0,0,0,1,0,0,0⟩
  | 5 => ⟨0,0,0,0,0,1,0,0⟩
  | 6 => ⟨0,0,0,0,0,0,1,0⟩
  | 7 => ⟨0,0,0,0,0,0,0,1⟩
  | _ => ⟨0,0,0,0,0,0,0,0⟩

def exponent : List ℕ → Expo
  | [] => ⟨0,0,0,0,0,0,0,0⟩
  | n :: t => exponent t + atom n

theorem one_atom (n : ℕ) (hn : n < 8) : monomial (op f) (atom n) = op f (n+1) := by
  interval_cases n <;> simp [atom,monomial]

theorem monomial_list (l : List ℕ) (h : ∀ j ∈ l, j < 8) :
    monomial (op f) (exponent l) = applyList (Q f) l := by
  induction l with
  | nil => simp [exponent,monomial,applyList]
  | cons n l ih =>
    rw [exponent,product _ (commute f),one_atom f n (h n List.mem_cons_self),
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rfl

def combined (i j : Fin 20) := exponent (dualFactors i) + exponent (factors j)

def rawValue (i j : Fin 20) : ℤ :=
  if (Direct.index j).1 = (Direct.index i).1 then
    numbers.value (combined i j) / (scale (dualFactors i) * scale (factors j))
  else 0

theorem dual_bound : ∀ i, ∀ n ∈ dualFactors i, n < 8 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem covered : ∀ i j, (Direct.index j).1 = (Direct.index i).1 →
    0 < numbers.order (combined i j) := by decide +kernel

def rawTest (h : divisible f) (i : Fin 20) : CH (model f) 0 →+ ℤ :=
  (test f h (dualFactors i)).comp (select f (Direct.index i).1)

theorem raw_pair (h : divisible f) (laws : Laws (integral f)) (i j : Fin 20) :
    rawTest f h i (generator f h j) = rawValue i j := by
  rw [rawTest,AddMonoidHom.comp_apply,generator_select,rawValue]
  split
  · rename_i he
    have hv := Table.read numbers_valid laws _ (covered i j he)
    rw [← hv,integral,combined,product _ (commute f),
      monomial_list f _ (dual_bound i),monomial_list f _ (factor_bound j)]
    change _ = degreeOn f (applyList (Q f) (dualFactors i)
      (applyList (Q f) (factors j) (basePoint f))) / _
    rw [← generator_scale f h j,map_zsmul,map_zsmul,← test_scale f h,
      zsmul_eq_mul,Int.cast_id,← mul_assoc,mul_comm (scale (factors j)),
      Int.mul_ediv_cancel_left _ (mul_ne_zero (scale_ne _) (scale_ne _))]
  · exact map_zero _

#print axioms covered
#print axioms raw_pair

end H4.Stacks433.Two.Ground.TopNumbers
end
