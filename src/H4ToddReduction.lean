import H4ToddBaseChange
import H4CorrectedChern
import H4ResidueHeight

/-!
# 補正順像の具体的な三成分を還元と接続する

同次元でのノルム公式はグラフにも通常の固有順像にも共用する。
次元が下がる場合の入力は一般ファイバーが曲線の場合に限る。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM.Truncated
open Generic Generic.Cycles Generic.Cycles.Product Corrected
variable {k : Type} [Field k] {P : Scheme.{0}} {p : P ⟶ Spec (.of k)}

/-- 射ごとの追加の消滅条件は次元差 1 のみ。-/
def CurveDegree (a : Source p) : Prop :=
  ∀ (x : a.Y) (u : kappa x) (z : Z a.Y), DivisorAt x u z →
    Order.height (a.f x) + 1 = Order.height x → fiberDegree a.f (a.f x) z = 0

theorem height_step (a : Source p) (x y : a.Y) (h : y ⋖ x) :
    Order.height y + 1 = Order.height x := by
  have H := Low.height_add (a.f ≫ p)
  have ne : Order.coheight x ≠ ⊤ := by
    intro e
    exact a.finiteDim (by rw [← H x,e,add_top])
  apply WithTop.add_right_cancel ne
  change (Order.height y + 1) + Order.coheight x = Order.height x + Order.coheight x
  rw [H x,add_assoc,add_comm 1,← Low.graded_of_finiteType (a.f ≫ p) x y h,H y]

variable [LocallyOfFiniteType p]

theorem proper_criterion (a : Source p) (norm : NormFormula a.f) (curve : CurveDegree a) :
    DivisorCriterion a.f :=
  divisorCriterion_of_curveDegree a.f (height_step a)
    (fun x h => (ResidueHeight.height_image p a.f x
      (Nat.ne_of_gt ((fieldDegree_pos_iff _).mpr h))).symm) norm curve

/-- 三成分のうち高次二成分の構成。 -/
def fromCycles (norm : ∀ a : Source p, NormFormula a.f)
    (curve : ∀ a : Source p, CurveDegree a)
    (cap : ∀ a : Source p, ℕ → AddMonoid.End (CH a.Y 8)) : ChernData p where
  descend a := proper_criterion a (norm a) (curve a)
  cap := cap

variable [IsIntegral P] {r : Resolution p} {d : ℤ}
    (norm : ∀ a : Source p, NormFormula a.f) (curve : ∀ a : Source p, CurveDegree a)
    (cap : ∀ a : Source p, ℕ → AddMonoid.End (CH a.Y 8))

/-- 次数公式と主因子を同時に与える。ここでの T は上の三成分を持つ補正順像の計算。 -/
theorem formula_of_cycles
    {T : ∀ W : Source p, Chart (corrected (fromCycles norm curve cap).terms) W}
    (H : Corrected.Intersection T d) (bd : BoundaryFormula p r) (log : LogResolution p) :
    (corrected (fromCycles norm curve cap).terms).Formula r d :=
  H.formula bd log norm

def comparison_of_cycles
    {T : ∀ W : Source p, Chart (corrected (fromCycles norm curve cap).terms) W}
    (H : Corrected.Intersection T d) (bd : BoundaryFormula p r) (log : LogResolution p) :
    let C := corrected (fromCycles norm curve cap).terms
    (C.M d ⧸ C.vPart d) ≃+ chow P d :=
  (reduction (fromCycles norm curve cap).terms).comparison
    (formula_of_cycles norm curve cap H bd log)

#print axioms proper_criterion
#print axioms formula_of_cycles
#print axioms comparison_of_cycles
end H4.LM.Truncated
end
