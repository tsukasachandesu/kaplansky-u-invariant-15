import H4EulerComparison
import H4EulerRoot
import H4EulerGraded

/-!
# 通常の Gr から補正付きの切断塔を引き戻す

整数の一因子で制限と可換なことを使い、同じ切断の一次・二次係数と
その任意の積についても法 8 で三成分の制限を比較する。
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

open H4.LM.Truncated H4.LM.Corrected H4.Generic.Cycles.Frame
open H4.Stacks433.EulerGeometry H4.Stacks433.B.TwoGeneration
open H4.Work.T09.Direct (applyList)
open H4.Work.T10 (mod8 mod8_reduce)
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := noeth Gr.scalar

alias transport := EulerGeometry.transport_polynomials

abbrev ρ := mod8 Gr.restrictCH
abbrev s (i : ℕ) := mod8End (U i)

theorem restrict_eight (i : ℕ) (x : CH Gr.scheme 8) :
    ρ (s i x) = Euler.q i (ρ x) := by
  obtain ⟨z,rfl⟩ := reduce_surjective 8 x
  rw [s,ρ,Euler.q,mod8End_reduce,mod8_reduce,mod8_reduce,mod8End_reduce,restrict]

theorem coefficients (i : ℕ) :
    operators.linear i = firstPolynomial s i ∧
    operators.quadratic i = secondPolynomial 6 s i := by
  have e : s = EulerGeometry.series space line 6 := funext (moment_mod8 space line charts)
  rw [e]
  exact ⟨cuts_linear space line charts (Cotangent.models _) i,
    cuts_quadratic space line charts (Cotangent.models _) i⟩

theorem restrict_coefficients (i : ℕ) (z : CH Gr.scheme 8) :
    ρ (operators.linear i z) = Euler.actual.linear i (ρ z) ∧
    ρ (operators.quadratic i z) = Euler.actual.quadratic i (ρ z) := by
  rw [(coefficients i).1,(coefficients i).2,Euler.actual_linear,Euler.actual_quadratic]
  exact transport ρ s Euler.q restrict_eight 6 i z

/-- 切断の三成分を制限する。入力は一般の三つ組でよい。 -/
theorem restrict_op (i : ℕ) (x : Carrier Gr.scheme) :
    restrictAll ρ (operators.op i x) = Euler.actual.op i (restrictAll ρ x) := by
  change (ρ (s i x.1),ρ (s i x.2.1 + operators.linear i x.1),
    ρ (s i x.2.2 + operators.linear i x.2.1 + operators.quadratic i x.1)) = _
  rw [map_add,map_add,map_add,restrict_eight,restrict_eight,restrict_eight,
    (restrict_coefficients i x.1).1,(restrict_coefficients i x.1).2,
    (restrict_coefficients i x.2.1).1]
  rfl

theorem restrict_product (l : List ℕ) (x : Carrier Gr.scheme) :
    restrictAll ρ (applyList operators.op l x) =
      applyList Euler.actual.op l (restrictAll ρ x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change restrictAll ρ (applyList operators.op l (operators.op (i+1) x)) =
      applyList Euler.actual.op l (Euler.actual.op (i+1) (restrictAll ρ x))
    rw [ih,restrict_op]

#print axioms restrict_coefficients
#print axioms restrict_op
#print axioms restrict_product

abbrev C := corrected (B.canonical Gr.structureMap)
abbrev base := baseSource Two.Plucker.qp
abbrev change := (restrictAll ρ).toAddMonoidHom

theorem restrict_base :
    change (C.gen base) = fiberGroup.gen (baseSource IAS.model_qp) := by
  have : Etale base.f := inferInstanceAs (Etale (𝟙 Gr.scheme))
  have e : (C.gen base).2 = 0 := terms_etale (Cotangent.models _) base
  have a : (C.gen base).1 = reduce 8 (prime 0 (genericPoint Gr.scheme)) :=
    (baseSource_unit Two.Plucker.qp (B.canonical Gr.structureMap)).2
  have b : (fiberGroup.gen (baseSource IAS.model_qp)).1 =
      reduce 8 (prime 0 (genericPoint Gr.fiber)) := (baseSource_unit IAS.model_qp fiberTerms).2
  have h : (fiberGroup.gen (baseSource IAS.model_qp)).2 = 0 := unit_zero Euler.actual IAS.model_qp
  refine Prod.ext ?_ ?_
  · change ρ (C.gen base).1 = _
    rw [a,b,ρ,mod8_reduce,Gr.restrict_unit]
  change (ρ (C.gen base).2.1,ρ (C.gen base).2.2) = _
  rw [e,h]
  exact Prod.ext (map_zero _) (map_zero _)

/-- 通常の Gr の基本類から作った補正付きの積。 -/
def word (l : List ℕ) : Carrier Gr.scheme :=
  applyList operators.op (Two.indices l) (C.gen base)

theorem restrict_cuts (l : List ℕ) (pos : ∀ i ∈ l, 0 < i) :
    change (word l) = Cuts.correctedWord l := by
  rw [word,Euler.tower _ pos,lifted]
  exact (restrict_product _ _).trans (congrArg (applyList Euler.actual.op _) restrict_base)

/-- 通常の Gr の作用素も次数に制限を置かず射影閉包の切断で計算できる。 -/
theorem operator_cut (i : ℕ) :
    operators.op i = cuts space line (chernData (Cotangent.models Gr.structureMap)) (6+i) :=
  Work.T06.coefficients _ (U i) (cuts_shift space line (chernData (Cotangent.models _)) (6+i))
    (fun x => (cuts_head space line _ (6+i) x).trans
      (DFunLike.congr_fun (moment_mod8 space line charts i).symm x))

theorem word_mem (l : List ℕ) (pos : ∀ i ∈ l, 0 < i) : word l ∈ C.M l.sum := by
  induction l using List.reverseRecOn with
  | nil =>
    have e : Corrected.codim base = 0 := sub_self _
    change C.gen base ∈ C.M 0
    exact Submodule.subset_span ⟨base,0,by decide,by simp [e],by simp⟩
  | append_singleton l i ih =>
    have a : word (l ++ [i]) = operators.op i (word l) := append_factor _ _ _ (pos i (by simp)) _
    rw [a,operator_cut,List.sum_append,List.sum_singleton,Nat.cast_add]
    exact cut_graded space line charts (Cotangent.models _) i (ih fun j hj => pos j (by simp [hj]))

/-- 任意の重みの切断で得た類を、二つの補正ごと通常の Gr に持ち上げる。 -/
theorem products_lift (n : ℕ) :
    Cuts.products n ≤ (C.M n).toAddSubgroup.map change := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨l,rfl,pos,rfl⟩
  exact ⟨_,word_mem l pos,restrict_cuts l pos⟩

theorem lift_reduction (n : ℕ) :
    chow Gr.fiber n ≤ ((C.M n).toAddSubgroup.map change).map (reduction fiberTerms).red := by
  rw [← Cuts.onto]
  exact AddSubgroup.map_mono (products_lift n)

#print axioms operator_cut
#print axioms word_mem
#print axioms restrict_base
#print axioms restrict_cuts
#print axioms products_lift
#print axioms lift_reduction

end H4.Stacks433.Two.Universal
end
