import H4EulerClasses
import H4EulerComparison

/-!
# 通常の Gr の積による二つの補正類と七分割

分裂模型への単射を仮定せず、Gr の積の制限が一般ファイバーの
補正群の具体的な元を与えることを三成分について証明する。
-/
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
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T09.GrNumbers
open H4.CommonField H4.CommonField.Eighth H4.Stacks433.B.TwoGeneration
open H4.Stacks433.Two.Euler
open scoped IsMulCommutative
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := noeth Gr.scalar
set_option maxRecDepth 3072

/-- 添字を 1 だけずらす慣例を保ったまま、Gr 上ですべての項を作る。 -/
def combination (ts : List (ℤ × List ℕ)) : G :=
  (ts.map fun t => t.1 • listWord U t.2).sum

theorem first_combination : firstQ U = combination firstTerms := by
  change listWord U [0,0,0,1] - (3 : ℤ) • listWord U [0,1,1] - listWord U [0,0,2] +
    (5 : ℤ) • listWord U [1,2] + listWord U [0,3] - (5 : ℤ) • listWord U [4] = _
  simp only [combination,firstTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    one_zsmul,neg_zsmul,add_zero]
  abel

theorem second_combination :
    secondQ U = combination (secondTerms ++ [(36,[7])]) := by
  rw [secondQ,combination,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero]
  rfl

theorem toFiber_combination (ts : List (ℤ × List ℕ)) :
    GrNumbers.toFiber (combination ts) = readMoment (polynomial moments ts) := by
  simp only [GrNumbers.toFiber,combination,polynomial,AddMonoidHom.map_list_sum,
    List.map_map,Function.comp_def,map_zsmul,restrict_word,read_word]

/-- Q₂ の二つの補正を通常の Gr から同時に持ち上げる。 -/
theorem pair_value :
    classQ U = (q2,readMoment (firstNewton moments),readMoment (newtonQ moments)) := by
  rw [classQ,first_combination,second_combination,toFiber_combination,toFiber_combination,
    ← linear_list,← quadratic_list]
  have e : GrNumbers.toFiber (grWord U 0) = q2 := by
    change reduce 8 (Gr.restrictCH (listWord U [1])) = _
    rw [restrict_word]
    rfl
  rw [e]

theorem pair_mem : classQ U ∈ fiberGroup.M 2 := pair_value.symm ▸ pair_class

theorem pair_match (τ : Symmetric.F →+* ℂ) : Matches τ q2 (classQ U) :=
  ⟨_,pair_mem,congrArg Prod.fst pair_value,rfl⟩

/-- 二乗の二次項には c⁸ 自身を使う。 -/
def square : Carrier Gr.fiber :=
  (GrNumbers.toFiber (grWord U 1),GrNumbers.toFiber (firstSquare U),
    GrNumbers.toFiber (listWord U (List.replicate 8 0)))

theorem toFiber_power (n : ℕ) :
    GrNumbers.toFiber (listWord U (List.replicate n 0)) = readMoment (moments 1 ^ n) := by
  rw [GrNumbers.toFiber,restrict_word,power_word,read_word]

theorem square_value :
    square = (q11,readMoment (2*moments 1^5),readMoment (moments 1^8)) := by
  have e : GrNumbers.toFiber (grWord U 1) = q11 := by
    change reduce 8 (Gr.restrictCH (listWord U [0,0])) = _
    rw [restrict_word]
    rfl
  rw [square,e,toFiber_power,firstSquare]
  have h : GrNumbers.toFiber ((2 : ℤ) • grWord U 7) =
      (2 : ℤ) • GrNumbers.toFiber (listWord U (List.replicate 5 0)) := by
    rw [GrNumbers.toFiber,GrNumbers.toFiber,map_zsmul,map_zsmul]
    rfl
  rw [h,toFiber_power,two_mul,map_add]
  rw [show (2 : ℤ) = 1 + 1 by decide,add_zsmul,one_zsmul]

theorem square_mem : square ∈ fiberGroup.M 2 := square_value.symm ▸ square_class

theorem square_match (τ : Symmetric.F →+* ℂ) : Matches τ q11 square :=
  ⟨_,square_mem,congrArg Prod.fst square_value,rfl⟩

theorem seven (l : List ℕ) (hl : l ∈ fiveLists) :
    ρ₂ (Cuts.correctedWord l).2.1 = sumTop U (cartan l) := by
  rw [seven_cuts l hl,sumTop]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [topWord,restrict_word]
  rfl

#print axioms pair_mem
#print axioms square_mem
#print axioms seven

variable (τ : Symmetric.F →+* ℂ)

theorem specialize_word (l : List ℕ) :
    specializeGr τ (listWord U l) = targetWord τ l := by
  rw [specializeGr,AddMonoidHom.comp_apply,restrict_word,word_specialize,specialize_unit_fiber]
  rfl

theorem specialize_combination (ts : List (ℤ × List ℕ)) :
    specializeGr τ (combination ts) = targetPolynomial τ ts := by
  simp only [combination,targetPolynomial,AddMonoidHom.map_list_sum,List.map_map,
    Function.comp_def,map_zsmul,specialize_word]

theorem specialize_pair : restrictAll (fromGeneric τ 8) (classQ U) = targetPair τ := by
  rw [classQ,first_combination,second_combination]
  change (fromGeneric τ 8 (reduce 8 (Gr.restrictCH (listWord U [1]))),
    fromGeneric τ 8 (reduce 8 (Gr.restrictCH (combination firstTerms))),
    fromGeneric τ 8 (reduce 8 (Gr.restrictCH (combination (secondTerms ++ [(36,[7])]))))) = _
  rw [reduce_specialize,reduce_specialize,reduce_specialize,targetPair,← specialize_word,
    ← specialize_combination,← specialize_combination]
  rfl

theorem specialize_square : restrictAll (fromGeneric τ 8) square = targetSquare τ := by
  change (fromGeneric τ 8 (reduce 8 (Gr.restrictCH (listWord U [0,0]))),
    fromGeneric τ 8 (reduce 8 (Gr.restrictCH ((2 : ℤ) • listWord U [0,0,0,0,0]))),
    fromGeneric τ 8 (reduce 8 (Gr.restrictCH (listWord U [0,0,0,0,0,0,0,0])))) = _
  rw [reduce_specialize,reduce_specialize,reduce_specialize,map_zsmul,map_zsmul,targetSquare,
    ← specialize_word,← specialize_word,← specialize_word]
  rfl

#print axioms specialize_word
#print axioms specialize_pair
#print axioms specialize_square

end H4.Stacks433.Two.Universal
end
