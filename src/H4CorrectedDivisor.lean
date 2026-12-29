import H4CorrectedReduction

/-!
# 主因子の消滅を因子の計算に帰着する

LM の GraphInput は同じ直線束の二つの有効因子の差を与える。
補正 Chow 群では v 倍を除いた切断公式と直線束のテンソル積の加法性を用いる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Corrected

variable {k : Type} [Field k] {P : Scheme.{0}} [IsIntegral P] {p : P ⟶ Spec (.of k)}
  {A : Type*} [AddCommGroup A] [Module (ZMod 8) A]
  (C : Corrected p A) (r : Resolution p) (d : ℤ)

/-- 次数公式の該当する一成分。 -/
def DegreeFormula : Prop := ∀ a : Source p, codim a = d →
  C.gen a - a.degree • C.gen (r.model a.image) ∈ C.multiples d

/-- 第一 Chern 類を基礎スキームに押し出して次数 d を取り、v 倍を除いたもの。
    補正 Chow 群上の積は不要。 -/
structure DivisorLaw where
  first : ∀ W : Source p, Line W.Y → A ⧸ C.multiples d
  empty : ∀ {W : Source p} {a : Line W.Y}, Cut p W a [] → first W a = 0
  component : ∀ {W : Source p} {a : Line W.Y} {D : Source p} {f : Line W.Y → Line D.Y},
    Cut p W a [⟨D,f⟩] → first W a =
      QuotientAddGroup.mk (if codim D = d then C.gen D else 0)
  add : ∀ (W : Source p) (a b : Line W.Y),
    first W (Line.tensor a b) = first W a + first W b
  change : ∀ {W : Source p} {a b : Line W.Y},
    Same p ⟨W,[a]⟩ ⟨W,[b]⟩ → first W a = first W b

variable {C r d}

theorem DegreeFormula.push (hf : C.DegreeFormula r d) (D : Source p) :
    QuotientAddGroup.mk (C.liftCycle r d ((images p).push D)) =
      (QuotientAddGroup.mk (if codim D = d then C.gen D else 0) : A ⧸ C.multiples d) := by
  change QuotientAddGroup.mk (C.liftCycle r d (Finsupp.single D.image D.degree)) = _
  rw [liftCycle,Finsupp.liftAddHom_apply_single]
  change QuotientAddGroup.mk
    (D.degree • (if pointCodim D.image = d then C.gen (r.model D.image) else 0)) = _
  have he : D.degree • (if pointCodim D.image = d then C.gen (r.model D.image) else 0) =
      if codim D = d then D.degree • C.gen (r.model D.image) else 0 := by
    by_cases hz : D.degree = 0
    · simp [hz]
    rw [pointCodim_image D hz]
    split <;> simp
  rw [he]
  split
  · next h =>
      have eq := (QuotientAddGroup.eq_zero_iff (N := C.multiples d) _).mpr (hf D h)
      rw [QuotientAddGroup.mk_sub,sub_eq_zero] at eq
      exact eq.symm
  · rfl

namespace DivisorLaw
variable (L : C.DivisorLaw d) (hf : C.DegreeFormula r d)
include hf

theorem divisor {W : (system p).Obj} {a : (system p).B W} {z : Generic.Cycles.Cycle P}
    (h : (images p).Divisor W a z) :
    QuotientAddGroup.mk (C.liftCycle r d z) = L.first W a := by
  induction h with
  | empty he => rw [map_zero,QuotientAddGroup.mk_zero,L.empty he]
  | @component a D he =>
    exact (hf.push D.1).trans (L.component (W := W) (a := a) (D := D.1) (f := D.2) he).symm
  | add _ _ ha hb => rw [map_add,QuotientAddGroup.mk_add,ha,hb]; exact (L.add ..).symm
  | change he _ ih => exact ih.trans (L.change he)

include L in
theorem formula (graph : (images p).GraphInput) : C.Formula r d where
  degree := hf
  principal z hz := by
    obtain ⟨W,a,u,v,hu,hv,rfl⟩ := graph z hz
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [map_sub, QuotientAddGroup.mk_sub, L.divisor hf hu, L.divisor hf hv, sub_self]

end DivisorLaw
#print axioms DivisorLaw.formula
end H4.LM.Corrected
end
