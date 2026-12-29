import H4CorrectedPrincipal

/-!
# 補正順像の次数公式と主因子

LevineMorel の境界展開を使う経路。小さい台の項の消滅は
System.Images.resolve_push の整係数での帰納法を再利用する。
補正順像の次数公式や補正類での有理同値は仮定しない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory H4.Generic.Cycles
namespace H4.LM.Corrected
open System.Images
variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}
    {A : Type*} [AddCommGroup A] [Module (ZMod 8) A]
    {C : Corrected p A} {r : Resolution p} {d : ℤ}

/-- 補正順像を v 倍で割った後の加法的特殊化。 -/
structure Specialization (C : Corrected p A) (d : ℤ) where
  apply : (system p).Plus →+ A ⧸ C.multiples d
  bare : ∀ W : Source p, apply ((system p).gen ((system p).bare W)) =
    QuotientAddGroup.mk (if codim W = d then C.gen W else 0)

namespace Specialization
variable (F : C.Specialization d)

def divisorLaw : C.DivisorLaw d where
  first W a := F.apply ((system p).gen ⟨W,[a]⟩)
  empty := by
    intro W a h
    have e : (system p).cut W a [] := h
    rw [(system p).gen_additive.sect [] e]
    exact map_zero _
  component := by
    intro W a D f h
    have e : (system p).cut W a [⟨D,f⟩] := h
    rw [(system p).gen_additive.sect [] e]
    simpa [System.onPart,System.bare] using F.bare D
  add := by
    intro W a b
    exact (congrArg F.apply ((system p).gen_additive.law (Y := W) a b [])).trans
      (map_add _ _ _)
  change := by
    intro W a b h
    exact congrArg F.apply ((system p).gen_additive.iso (w := ⟨W,[a]⟩) (w' := ⟨W,[b]⟩) h)

include F in
theorem degree (bd : BoundaryFormula p r) : C.DegreeFormula r d := by
  intro W hw
  have e := congrArg F.apply
    (resolve_push (models p r) (degreeInput p r Source.finiteDim bd) W)
  change F.apply (System.Images.resolve (models p r) (Finsupp.single W.image W.degree)) =
    F.apply ((system p).gen ((system p).bare W)) at e
  rw [resolve_single,map_zsmul] at e
  change W.degree • F.apply ((system p).gen ((system p).bare (r.model W.image))) =
    F.apply ((system p).gen ((system p).bare W)) at e
  rw [F.bare,F.bare,if_pos hw] at e
  apply (QuotientAddGroup.eq_zero_iff _).mp
  rw [QuotientAddGroup.mk_sub,QuotientAddGroup.mk_zsmul,sub_eq_zero]
  by_cases hz : W.degree = 0
  · simpa only [hz,zero_smul] using e.symm
  rw [if_pos ((codim_model r W.image).trans ((pointCodim_image W hz).trans hw))] at e
  exact e.symm

include F in
theorem formula (bd : BoundaryFormula p r) (log : LogResolution p)
    (norm : ∀ W : Source p, NormFormula W.f) : C.Formula r d :=
  F.divisorLaw.formula (F.degree bd) (graph_of_norm log norm)

include F in
theorem principal (bd : BoundaryFormula p r) (log : LogResolution p)
    (norm : ∀ W : Source p, NormFormula W.f) (z : Z P) (hz : Principal z) :
    C.liftCycle r d z ∈ C.multiples d :=
  (F.formula bd log norm).principal z hz

#print axioms degree
#print axioms principal
end Specialization
end H4.LM.Corrected
end
