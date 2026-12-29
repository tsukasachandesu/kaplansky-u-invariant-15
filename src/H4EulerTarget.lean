import H4EulerInitialLift
import H4EulerComparison
import H4CommonRead

/-!
# 一般ファイバーと通常の Gr の作用を共通の複素模型に移す

初期体上の同じ射影束を使い、複素模型の商束の作用を全ての整数類で同定する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame
open H4.Work.T05 H4.Work.T06 H4.Work.T10.Family
open H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.Stacks433.A3 H4.Stacks433.EulerGeometry H4.Stacks433.EulerGeometry.Projective
namespace H4.Stacks433.Two.Ground
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 230000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

local instance : AlgebraicGeometry.IsNoetherian Gr.ground := Diagonal.noeth Gr.groundMap
local instance : IsIntegral Gr.ground := integral_ground
local instance : AlgebraicGeometry.IsNoetherian Gr.fiber := Diagonal.noeth Gr.scalar
open H4.Work.T10 H4.Work.T05.OnFiber
open H4.LM.BaseChange
attribute [local instance] noethStage stageIntegral rootsChar

open H4.CommonField H4.CommonField.Eighth H4.Work.T09.Direct
variable (τ : Symmetric.F →+* ℂ)

theorem specialize_quotient (i : ℕ) (x : CH Gr.fiber 0) :
    fromGeneric τ 0 (B.TwoGeneration.Q i x) = Q (H4.CommonField.root τ) i (fromGeneric τ 0 x) := by
  obtain ⟨y,rfl⟩ := h_onto 0 x
  rw [← h_quotient,generic_square,generic_square]
  exact base_quotient (RingHom.id K₀) (H4.CommonField.root τ) i y

theorem specialize_sub (i : ℕ) (x : CH Gr.fiber 0) :
    fromGeneric τ 0 (rankSix Six.sub i x) = U (H4.CommonField.root τ) i (fromGeneric τ 0 x) := by
  rw [Universal.fiber_sub,sub_read]
  exact read_natural _ _ _ (specialize_quotient τ) i x

theorem specialize_operator (i : ℕ) (x : CH Gr.scheme 0) :
    specializeGr τ (Weight.shift grGrading Universal.U i x) =
      Q (H4.CommonField.root τ) i (specializeGr τ x) := by
  rw [Universal.shift_eq,specializeGr,AddMonoidHom.comp_apply,Universal.restrict]
  exact specialize_quotient τ i _

theorem specialize_subbundle (i : ℕ) (x : CH Gr.scheme 0) :
    specializeGr τ (Universal.sub i x) = U (H4.CommonField.root τ) i (specializeGr τ x) := by
  rw [specializeGr,AddMonoidHom.comp_apply,Universal.restrict_sub]
  exact specialize_sub τ i _

theorem specialize_list (l : List ℕ) (x : CH Gr.scheme 0) :
    specializeGr τ (applyList (Weight.shift grGrading Universal.U) l x) =
      applyList (Q (H4.CommonField.root τ)) l (specializeGr τ x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change specializeGr τ (applyList (Weight.shift grGrading Universal.U) l
      (Weight.shift grGrading Universal.U (i+1) x)) =
      applyList (Q (H4.CommonField.root τ)) l (Q (H4.CommonField.root τ) (i+1) (specializeGr τ x))
    rw [ih,specialize_operator]

#print axioms specialize_quotient
#print axioms specialize_sub
#print axioms specialize_operator
#print axioms specialize_subbundle
#print axioms specialize_list

/-- 三成分の直積上の全射性。ここでは補正部分群への所属を主張しない。 -/
theorem triples_onto : Function.Surjective (restrictAll (Initial.h 8)) := by
  rintro ⟨a,b,c⟩
  obtain ⟨a,rfl⟩ := h_onto 8 a
  obtain ⟨b,rfl⟩ := h_onto 8 b
  obtain ⟨c,rfl⟩ := h_onto 8 c
  exact ⟨(a,b,c),rfl⟩

theorem generic_triple (x : Carrier (model (RingHom.id K₀))) :
    restrictAll (fromGeneric τ 8) (restrictAll (Initial.h 8) x) =
      restrictAll (baseRes (RingHom.id K₀) (H4.CommonField.root τ) 8) x :=
  Prod.ext (generic_square τ 8 x.1)
    (Prod.ext (generic_square τ 8 x.2.1) (generic_square τ 8 x.2.2))

theorem specialize_cuts (n : ℕ) (x : Carrier Gr.fiber) :
    restrictAll (fromGeneric τ 8) (fiberOp n x) =
      sectionOp (H4.CommonField.root τ) n (restrictAll (fromGeneric τ 8) x) := by
  obtain ⟨y,rfl⟩ := triples_onto x
  rw [← h_section,generic_triple,generic_triple]
  exact base_section (RingHom.id K₀) (H4.CommonField.root τ) n y

theorem specialize_actual (i : ℕ) (x : Carrier Gr.fiber) :
    restrictAll (fromGeneric τ 8) (Euler.actual.op i x) =
      sectionOp (H4.CommonField.root τ) (5+i) (restrictAll (fromGeneric τ 8) x) := by
  rw [actual,specialize_cuts]

theorem specialize_word (l : List ℕ) :
    restrictAll (fromGeneric τ 8) (Cuts.correctedWord l) = word (H4.CommonField.root τ) l := by
  rw [← h_word]
  exact (generic_triple τ _).trans (word_change (RingHom.id K₀) (H4.CommonField.root τ) l)

#print axioms triples_onto
#print axioms specialize_cuts
#print axioms specialize_actual
#print axioms specialize_word

end H4.Stacks433.Two.Ground
end
