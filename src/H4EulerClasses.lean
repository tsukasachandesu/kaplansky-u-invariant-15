import H4EulerRoot
import H4TwoSmall
import H4EighthComparison

/-!
# 一般ファイバーの二つの補正類と共通複素模型への制限

通常の商束の作用素を基本類に作用させて、三成分を明示する。
第一・第二補正を指定した同じ代表が補正群に入る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.Work.T06
open H4.Stacks433.A3
open H4.Generic.IncidenceChart H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
open H4.Stacks433.B.TwoGeneration H4.Stacks433.EulerGeometry
namespace H4.Stacks433.Two.Euler
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar

open scoped IsMulCommutative
open H4.Work.T09.Direct (applyList)

def readMoment : momentRing →+ CH Gr.fiber 8 :=
  AddMonoidHom.mk' (fun f : momentRing => f.val (reduce 8 (prime 0 (genericPoint Gr.fiber))))
    (by intros; rfl)

theorem read_product (a b : momentRing) :
    readMoment (a*b) = opMap a (readMoment b) := rfl

theorem word_reduction (l : List ℕ) (x : CH Gr.fiber 0) :
    opMap (wordValue moments l) (reduce 8 x) = reduce 8 (applyList Q l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have e : wordValue moments (i::l) = wordValue moments l * moments (i+1) :=
      mul_comm _ _
    rw [e]
    change opMap (wordValue moments l) (mod8End (Q (i+1)) (reduce 8 x)) = _
    rw [mod8End_reduce,ih]
    rfl

theorem read_word (l : List ℕ) :
    readMoment (wordValue moments l) =
      reduce 8 (applyList Q l (prime 0 (genericPoint Gr.fiber))) := word_reduction l _

def readTriple (x : momentRing × momentRing × momentRing) : Carrier Gr.fiber :=
  (readMoment x.1,readMoment x.2.1,readMoment x.2.2)

theorem product (i : ℕ) (x : momentRing × momentRing × momentRing) :
    rootOperators.op i (readTriple x) =
      readTriple (convolution (moments i,rootLinear i,rootQuadratic i) x) := by
  simp only [readTriple,convolution,map_add,read_product]
  rfl

theorem start_value : lifted rootOperators IAS.model_qp [] = readTriple (1,0,0) := by
  have h := (lifted_mem rootOperators IAS.model_qp [] 0 (by decide) (by decide)).2
  refine Prod.ext h ?_
  rw [unit_zero]
  change (0 : CH Gr.fiber 8 × CH Gr.fiber 8) = (readMoment 0,readMoment 0)
  rw [map_zero]
  rfl

theorem lift_pair : lifted rootOperators IAS.model_qp [2] =
    readTriple (moments 2,firstNewton moments,newtonQ moments) := by
  change rootOperators.op 2 (lifted rootOperators IAS.model_qp []) = _
  rw [start_value,product]
  simp [convolution,show rootLinear 2 = firstNewton moments by rfl,
    show rootQuadratic 2 = newtonQ moments by rfl]

theorem lift_square : lifted rootOperators IAS.model_qp [1,1] =
    readTriple (moments 1^2,2*moments 1^5,moments 1^8) := by
  change rootOperators.op 1 (rootOperators.op 1 (lifted rootOperators IAS.model_qp [])) = _
  rw [start_value,product,product]
  apply congrArg readTriple
  simp only [convolution,show rootLinear 1 = moments 1^4 by rfl,
    show rootQuadratic 1 = 4*moments 1^7 by rfl,mul_one,mul_zero,zero_add,add_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp
  · ring
  · ring
  · linear_combination (moments 1)^8 * char_eight

theorem pair_class :
    (q2,readMoment (firstNewton moments),readMoment (newtonQ moments)) ∈ fiberGroup.M 2 := by
  obtain ⟨m,e⟩ := lifted_mem rootOperators IAS.model_qp [2] 2 (by decide) (by decide)
  rw [lift_pair] at m e
  change readMoment (moments 2) = q2 at e
  rw [← e]
  exact m

theorem square_class :
    (q11,readMoment (2*moments 1^5),readMoment (moments 1^8)) ∈ fiberGroup.M 2 := by
  obtain ⟨m,e⟩ := lifted_mem rootOperators IAS.model_qp [1,1] 2 (by decide) (by decide)
  rw [lift_square] at m e
  change readMoment (moments 1^2) = q11 at e
  rw [← e]
  exact m

#print axioms word_reduction
#check pair_class
#print axioms pair_class
#check square_class
#print axioms square_class

end H4.Stacks433.Two.Euler
end

/-
## 商束の積を共通複素模型へ移す

任意の積と任意の係数で制限と簡約を交換する。試験束による読み取りの
仮定を使わず、二つの代表と七分割で必要な類を同じ模型に移す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.LM H4.LM.Truncated H4.LM.Corrected H4.LM.IAS
open H4.Work.T09 H4.Work.T09.Direct H4.Work.T10 H4.Work.T10.Family
open H4.CommonField H4.CommonField.Eighth H4.Stacks433.B.TwoGeneration
namespace H4.Stacks433.Two.Euler
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar

open scoped IsMulCommutative
attribute [local instance] integral_model H4.Work.T17.model_noetherian

variable (τ : Symmetric.F →+* ℂ)

theorem reduce_specialize (m : ℤ) (x : CH Gr.fiber 0) :
    fromGeneric τ m (reduce m x) = reduce m (fromGeneric τ 0 x) := by
  obtain ⟨z,rfl⟩ := cl_surj 0 x
  change baseRes Initial.toGeneric τ m (chowIso Initial.diagonal m (cl m z)) =
    reduce m (baseRes Initial.toGeneric τ 0 (chowIso Initial.diagonal 0 (cl 0 z)))
  rw [chowIso_cl,chowIso_cl]
  rfl

theorem word_specialize (l : List ℕ) (x : CH Gr.fiber 0) :
    fromGeneric τ 0 (applyList Q l x) =
      applyList (Eighth.ComplexModel.Q τ) l (fromGeneric τ 0 x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change fromGeneric τ 0 (applyList Q l (Q (i+1) x)) =
      applyList (Eighth.ComplexModel.Q τ) l (Eighth.ComplexModel.Q τ (i+1) (fromGeneric τ 0 x))
    rw [ih,← Eighth.ComplexModel.quotient_change]

/-- 添字は通常の Chern 次数から 1 を引く。 -/
def targetWord (l : List ℕ) : CH (Target τ) 0 :=
  applyList (Eighth.ComplexModel.Q τ) l (prime 0 (genericPoint (Target τ)))

theorem specialize_unit_fiber :
    fromGeneric τ 0 (prime 0 (genericPoint Gr.fiber)) = prime 0 (genericPoint (Target τ)) := by
  rw [← Gr.restrict_unit]
  exact specialize_unit τ

theorem target_moment (l : List ℕ) :
    fromGeneric τ 8 (readMoment (wordValue moments l)) = reduce 8 (targetWord τ l) := by
  rw [read_word,reduce_specialize,word_specialize,specialize_unit_fiber]
  rfl

theorem target_fiber (l : List ℕ) (m : ℤ) :
    fromGeneric τ m (reduce m (fiberWord l)) = reduce m (targetWord τ (indices l)) := by
  rw [fiberWord,reduce_specialize,word_specialize,specialize_unit_fiber]
  rfl

theorem seven_specialize (l : List ℕ) (hl : l ∈ fiveLists) :
    fromGeneric τ 2 (ρ₂ (Cuts.correctedWord l).2.1) =
      reduce 2 (((cartan l).map fun m => targetWord τ (indices m)).sum) := by
  rw [seven_cuts l hl,AddMonoidHom.map_list_sum,AddMonoidHom.map_list_sum,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  exact target_fiber τ m 2

#print axioms target_moment
#check seven_specialize
#print axioms seven_specialize
/-- 係数を含めた Newton 和の積のリスト。 -/
def firstTerms : List (ℤ × List ℕ) :=
  [(1,[0,0,0,1]),(-3,[0,1,1]),(-1,[0,0,2]),(5,[1,2]),(1,[0,3]),(-5,[4])]

def polynomial {R : Type} [CommRing R] (a : ℕ → R) (ts : List (ℤ × List ℕ)) : R :=
  (ts.map fun t => t.1 • wordValue a t.2).sum

section
variable {R : Type} [CommRing R] (a : ℕ → R)
theorem linear_list : firstNewton a = polynomial a firstTerms := by
  norm_num [polynomial,firstNewton,firstTerms,wordValue,zsmul_eq_mul]
  ring

theorem quadratic_list : newtonQ a = polynomial a (secondTerms ++ [(36,[7])]) := by
  simp only [newtonQ,polynomial,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,zsmul_eq_mul,Int.cast_ofNat]
  rw [show wordValue a [7] = a 8 by simp [wordValue]]

theorem power_word (n : ℕ) : a 1^n = wordValue a (List.replicate n 0) := by
  simp only [wordValue,List.map_replicate,List.prod_replicate,Nat.zero_add]

theorem power_list (j n : ℕ) :
    ↑j * a 1^n = polynomial a [(j,List.replicate n 0)] := by
  simp [polynomial,wordValue,zsmul_eq_mul]
end

def targetPolynomial (ts : List (ℤ × List ℕ)) : CH (Target τ) 0 :=
  (ts.map fun t => t.1 • targetWord τ t.2).sum

theorem target_polynomial (ts : List (ℤ × List ℕ)) :
    fromGeneric τ 8 (readMoment (polynomial moments ts)) = reduce 8 (targetPolynomial τ ts) := by
  simp only [polynomial,targetPolynomial,AddMonoidHom.map_list_sum,List.map_map,Function.comp_def,
    map_zsmul,target_moment]

def targetPair : Carrier (Target τ) :=
  (reduce 8 (targetWord τ [1]),
   reduce 8 (targetPolynomial τ firstTerms),
   reduce 8 (targetPolynomial τ (secondTerms ++ [(36,[7])])))

def targetSquare : Carrier (Target τ) :=
  (reduce 8 (targetWord τ [0,0]),
   reduce 8 ((2 : ℤ) • targetWord τ [0,0,0,0,0]),
   reduce 8 (targetWord τ [0,0,0,0,0,0,0,0]))

theorem pair_specialize :
    ∃ w ∈ fiberGroup.M 2, w.1 = q2 ∧ restrictAll (fromGeneric τ 8) w = targetPair τ := by
  refine ⟨_,pair_class,rfl,Prod.ext (target_fiber τ [2] 8) (Prod.ext ?_ ?_)⟩
  · change fromGeneric τ 8 (readMoment (firstNewton moments)) = _
    rw [linear_list]
    exact target_polynomial τ _
  change fromGeneric τ 8 (readMoment (newtonQ moments)) = _
  rw [quadratic_list]
  exact target_polynomial τ _

theorem square_specialize :
    ∃ w ∈ fiberGroup.M 2, w.1 = q11 ∧ restrictAll (fromGeneric τ 8) w = targetSquare τ := by
  refine ⟨_,square_class,rfl,Prod.ext (target_fiber τ [1,1] 8) (Prod.ext ?_ ?_)⟩
  · change fromGeneric τ 8 (readMoment (2*moments 1^5)) = _
    have e := power_list moments 2 5
    norm_num only [Nat.cast_ofNat] at e
    rw [e,target_polynomial]
    change reduce 8 ((2 : ℤ) • targetWord τ [0,0,0,0,0] + 0) = _
    rw [add_zero]
    rfl
  change fromGeneric τ 8 (readMoment (moments 1^8)) = _
  rw [power_word]
  exact target_moment τ _

#check pair_specialize
#print axioms pair_specialize
#check square_specialize
#print axioms square_specialize

end H4.Stacks433.Two.Euler
end
