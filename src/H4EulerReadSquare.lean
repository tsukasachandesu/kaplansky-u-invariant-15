import H4EulerTrial

/-! # 第 8 冪を六列で読み、第 8 行での値を決める -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Matrix
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Work.T04 H4.Work.T05 H4.Work.T05.OnFiber
open H4.Stacks433.Eighth.Quadric H4.LM
namespace H4.Stacks433.Eighth.ComplexModel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

open H4.CommonField H4.CommonField.Eighth H4.CommonField.Eighth.Sweeps
open H4.Generic.Cycles.Frame H4.Work.T09 H4.Work.T09.Direct H4.Work.T17
open H4.Stacks433.Two H4.Stacks433.Two.Euler H4.Stacks433.Two.Universal
open H4.Work.FlagProbe.Plane H4.LM.Truncated
attribute [local instance] integral_model model_noetherian
open H4.Work.T09.GrNumbers H4.Work.T09.Seed H4.Work.T05.Weight
variable {τ : Symmetric.F →+* ℂ} {E : ℕ → AddMonoid.End (CH (Target τ) 0)}
    {S : Sweeps τ E}

theorem target_degree (τ : Symmetric.F →+* ℂ) (l : List ℕ) :
    targetWord τ l ∈ degree (Target τ) 0 (l.sum+l.length) := by
  rw [← specialize_word]
  exact specialize_degree τ _ (listWord_degree U l)

theorem move_target (s : Sweeps.Step U S) {a b : ℕ} (h : Shape a b)
    (l : List ℕ) (bound : l.sum+l.length ≤ 8) :
    let B := S.row a b h
    B.move (targetWord τ l) = applyList (fiberC B.qp B.π B.line) l (Direct.start B.π) := by
  rw [← specialize_word]
  exact move_list s a b h l bound

def readWord (b : Tests (Target τ)) (i : Fin 20) (l : List ℕ) :=
  Direct.read b i (reduce 8 (targetWord τ l))

theorem read_column (s : Sweeps.Step U S) (i j : Fin 20) :
    readWord S.moments.tests i (factors j) =
      Direct.scale (factors j) • (if i = j then 1 else 0 : ZMod 8) := by
  rw [readWord,← specialize_word,← specialize_reduce,sample_cast]
  exact sample_column s i j

/-- 直交関係は射影後の交点次数で使うので、試験束からの単射は不要。 -/
theorem read_double (s : Sweeps.Step U S) (i : Fin 20) :
    let f := readWord S.moments.tests i
    f [0,0,2,2] = (2 : ℤ) • (f [0,0,5] - f [0,0,0,4] + f [0,0,1,3]) := by
  simp only [readWord,← map_sub,← map_add,← map_zsmul]
  apply S.read_equal
  intro j r hr
  have u : Used (index j).1 (index j).2.1 r := ⟨j,rfl,rfl,hr⟩
  rw [Sweeps.R,dif_pos u]
  let h := shape_used _ _ _ u
  let B := S.row _ _ h
  have e : B.move (targetWord τ [0,0,2,2]) = (2 : ℤ) •
      (B.move (targetWord τ [0,0,5]) - B.move (targetWord τ [0,0,0,4]) +
        B.move (targetWord τ [0,0,1,3])) := by
    rw [move_target s h _ (by decide),move_target s h _ (by decide),
      move_target s h _ (by decide),move_target s h _ (by decide)]
    exact trial_square B.qp B.π B.line _
  have a : targetWord τ [0,0,2,2] ∈ degree (Target τ) 0 8 := target_degree τ [0,0,2,2]
  have b : targetWord τ [0,0,5] ∈ degree (Target τ) 0 8 := target_degree τ [0,0,5]
  have c : targetWord τ [0,0,0,4] ∈ degree (Target τ) 0 8 := target_degree τ [0,0,0,4]
  have d : targetWord τ [0,0,1,3] ∈ degree (Target τ) 0 8 := target_degree τ [0,0,1,3]
  have y := (degree (Target τ) 0 8).zsmul_mem
    (AddSubgroup.add_mem _ (AddSubgroup.sub_mem _ b c) d) (2 : ℤ)
  unfold Trial.measure
  simp only [AddMonoidHom.comp_apply,project_on_degree _ _ _ a,project_on_degree _ _ _ y]
  split
  · rw [map_zsmul,map_add,map_sub,e]
  · rfl

#print axioms read_double


theorem read_power (b : Direct.Tests (Target τ)) (i : Fin 20) :
    let f := readWord b i
    f (List.replicate 8 0) = f (factors 19) + ((-2 : ℤ) • f (factors 17) +
      ((3 : ℤ) • f (factors 15) + ((15 : ℤ) • f [0,0,2,2] +
      ((5 : ℤ) • f (factors 9) + (-6 : ℤ) • f (factors 8))))) := by
  simp only [readWord,eighth_reduction,targetPolynomial,eighthTerms,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_zsmul,map_add,map_zsmul]
  rfl

/-- 第 8 冪について全ての行で同じ六列公式を得る。 -/
theorem read_power_columns (s : Sweeps.Step U S) (i : Fin 20) :
    readWord S.moments.tests i (List.replicate 8 0) =
      (if i = 19 ∨ i = 15 ∨ i = 9 then 2 else
        if i = 17 ∨ i = 12 ∨ i = 8 then 4 else 0 : ZMod 8) := by
  rw [read_power,read_double s]
  change _ + ((-2 : ℤ) • _ + ((3 : ℤ) • _ + ((15 : ℤ) • ((2 : ℤ) •
    (readWord S.moments.tests i (factors 12) - readWord S.moments.tests i (factors 15) +
      readWord S.moments.tests i (factors 16))) + _))) = _
  simp only [read_column s]
  revert i
  decide

theorem read_square_top (s : Sweeps.Step U S) :
    Direct.read S.moments.tests 8 (targetSquare τ).2.2 = 4 := by
  change readWord S.moments.tests 8 (List.replicate 8 0) = _
  rw [read_power_columns s]
  decide

#print axioms read_power
#print axioms read_power_columns
#print axioms read_square_top

end H4.Stacks433.Eighth.ComplexModel
end
