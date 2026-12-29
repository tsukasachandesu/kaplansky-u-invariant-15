import H4Work03Proper
import H4DegreePencil
import H4LogResolution

/-! # B　Stacks のノルム公式を補正群の還元の核に使う

既に選んだ像の解消を主化に使う。次数公式と切断に関する仮定を明示し、
主因子の持ち上げ、ノルム、対数解消を独立な入力から取り除く。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.LM H4.LM.Corrected
namespace H4.Stacks433.B

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [LocallyOfFiniteType p]
    {A : Type*} [AddCommGroup A] [Module (ZMod 8) A] {C : Corrected p A}
    {r : Resolution p} {d : ℤ}

theorem formula (L : C.DivisorLaw d) (deg : C.DegreeFormula r d) : C.Formula r d :=
  L.formula deg (graph_of_norm (IAS.principalization r).log
    (fun W => Work.T03.norm_formula p W.f))

theorem kernel (R : C.Reduction) (L : C.DivisorLaw d) (deg : C.DegreeFormula r d) :
    (C.M d).toAddSubgroup ⊓ R.red.ker = C.multiples d :=
  (formula L deg).kernel R

/-- 塔の保存で使う次数 2 に限定した入口。 -/
theorem two {T : ∀ W : Source p, Chart C W} {B : Set (Decorated p)}
    (H : Intersection T 2) (bundle : ∀ w ∈ B, integral T 2 w ∈ C.multiples 2)
    (models : Pencil.Models B r 2) : C.Formula r 2 :=
  Pencil.formula_of_intersection H bundle models (IAS.principalization r).log
    (fun W => Work.T03.norm_formula p W.f)

#print axioms formula
#print axioms kernel
#print axioms two
end H4.Stacks433.B
end
