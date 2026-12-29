import H4EulerTopDegree
import H4EulerComparison
import H4EulerGroundDegrees
import H4FlagMomentExpansion

/-!
# 余次元射影と整数係数での試験

任意の類に切断列を作用させてから、次数を整数として割る。
Chow 群の半分の一意性や、2 を逆にする操作は使わない。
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

def divisible : Prop := ∀ i, 2 ≤ i → ∀ x, reduce 2 (Q f i x) = 0

theorem factor (h : divisible f) (l : List ℕ) (x : CH (model f) 0) :
    ∃ y, applyList (Q f) l x = scale l • y := by
  induction l generalizing x with
  | nil => exact ⟨x,(one_zsmul x).symm⟩
  | cons i l ih =>
    obtain ⟨z,hz⟩ : ∃ z, Q f (i+1) x = (if i = 0 then (1:ℤ) else 2) • z := by
      split
      · exact ⟨_,(one_zsmul _).symm⟩
      · exact (reduce_exact 2 _).mp (h _ (by omega) x)
    obtain ⟨y,hy⟩ := ih z
    refine ⟨y,?_⟩
    change applyList (Q f) l (Q f (i+1) x) = _
    rw [hz,map_zsmul,hy,← mul_smul,scale]

theorem integral_scale (h : divisible f) (l : List ℕ) (x : CH (model f) 0) :
    scale l * (degreeOn f (applyList (Q f) l x) / scale l) =
      degreeOn f (applyList (Q f) l x) := by
  obtain ⟨z,e⟩ := factor f h l x
  exact Int.mul_ediv_cancel_of_dvd (by
    rw [e,map_zsmul,zsmul_eq_mul,Int.cast_id]
    exact dvd_mul_right _ _)

def test (h : divisible f) (l : List ℕ) : CH (model f) 0 →+ ℤ where
  toFun x := degreeOn f (applyList (Q f) l x) / scale l
  map_zero' := by simp
  map_add' x y := by
    apply mul_left_cancel₀ (scale_ne l)
    rw [mul_add,integral_scale f h,integral_scale f h,integral_scale f h,map_add,map_add]

theorem test_scale (h : divisible f) (l : List ℕ) (x : CH (model f) 0) :
    scale l * test f h l x = degreeOn f (applyList (Q f) l x) :=
  integral_scale f h l x

def select (n : ℕ) : CH (model f) 0 →+ CH (model f) 0 :=
  projectCH (uniform_of_dimension_formula (Low.graded_of_finiteType (Family.proj f))) 0 n

theorem apply_degree (l : List ℕ) {x : CH (model f) 0} {n : ℕ}
    (hx : x ∈ degree (model f) 0 n) :
    applyList (Q f) l x ∈ degree (model f) 0 (n+l.sum+l.length) := by
  induction l generalizing x n with
  | nil => exact hx
  | cons i l ih =>
    have hx' : Q f (i+1) x ∈ degree (model f) 0 (n+(i+1)) := by
      have := charZero_stage f
      rw [quotient_action]
      exact Universal.act_degree _ _ _ _ hx
    rw [List.sum_cons,List.length_cons,show n+(i+l.sum)+(l.length+1) =
      n+(i+1)+l.sum+l.length by omega]
    exact ih hx'

theorem column_degree (j : Fin 20) :
    applyList (Q f) (factors j) (basePoint f) ∈ degree (model f) 0 (Direct.index j).1 := by
  have hx : basePoint f ∈ degree (model f) 0 0 := by
    refine ⟨_,single_hom ?_,rfl⟩
    rw [Nat.cast_zero,Order.coheight_eq_zero]
    exact fun _ _ => genericPoint_specializes _
  rw [← (sizes j).1]
  simpa only [zero_add] using apply_degree f (factors j) hx

def generator (h : divisible f) (j : Fin 20) : CH (model f) 0 :=
  select f (Direct.index j).1 (factor f h (factors j) (basePoint f)).choose

theorem generator_scale (h : divisible f) (j : Fin 20) :
    scale (factors j) • generator f h j = applyList (Q f) (factors j) (basePoint f) := by
  rw [generator,← map_zsmul,← (factor f h (factors j) (basePoint f)).choose_spec]
  exact projectCH_fix _ (column_degree f j)

theorem generator_select (h : divisible f) (j : Fin 20) (n : ℕ) :
    select f n (generator f h j) =
      if (Direct.index j).1 = n then generator f h j else 0 :=
  project_on_degree _ _ _ (projectCH_mem _ _ _ _)

#print axioms test_scale
#print axioms generator_scale
#print axioms generator_select

end H4.Stacks433.Two.Ground.TopNumbers
end
