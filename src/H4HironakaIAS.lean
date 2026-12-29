import H4PaperCycles
import H4CorrectedLayer
import H4CorrectedDivisor
import ResolutionCharZero.MainTheorem

/-!
# IAS 配布版の広中の定理を適用する入口

Lean 4.33.1 用。ResolutionCharZero.MainTheorem の証明項を直接適用する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM.IAS
local infixr:80 " ≫ₛ " => CategoryStruct.comp

variable {k : Type} [Field k] [CharZero k] {X P T : Scheme.{0}}

/-- 命題 9 C。一般ファイバーの滑らかさから、その全体を保つ固有な解消を得る。 -/
theorem resolveGenericFiber [IsIntegral X] [IsIntegral T]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (f : T ⟶ X)
    [LocallyOfFiniteType (f ≫ₛ s)] [QuasiCompact (f ≫ₛ s)]
    [Smooth (pullback.snd f (Generic.eta X))] :
    ∃ b : Hironaka.BlowupSeq T, IsIntegral b.top ∧ Smooth (b.topMap ≫ₛ f ≫ₛ s) ∧
      IsProper b.topMap ∧ IsIso (pullback.snd b.topMap (pullback.fst f (Generic.eta X))) :=
  LM.resolveGenericFiber Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds s f

/-- グラフ閉包から、一般ファイバーの変わらない射影的生成元を作る。 -/
theorem extendGraph [IsIntegral X] [IsIntegral T]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (g : P ⟶ X) (r : T ⟶ P) [IsProper r]
    [LocallyOfFiniteType (g ≫ₛ s)] [QuasiCompact (g ≫ₛ s)]
    (hq : QuasiProjective (r ≫ₛ g ≫ₛ s))
    [Smooth (pullback.snd (r ≫ₛ g) (Generic.eta X))] :
    ∃ (a : Source (g ≫ₛ s)) (π : a.Y ⟶ T), a.f = π ≫ₛ r ∧ IsProper π ∧
      IsIso (pullback.snd π (pullback.fst (r ≫ₛ g) (Generic.eta X))) :=
  LM.extendGraph Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds
    (blowupPreservesQP k) s g r hq

/-- H4.Geometry.LMInputs.resolution に渡すモデル。 -/
def resolution (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (qp : QuasiProjective p) : Resolution p :=
  resolutionOfHironaka Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds
    p qp (blowupPreservesQP k)

open Generic Generic.Cycles

section Reduction
variable [IsIntegral X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (qp : QuasiProjective p)
    {A : Type*} [AddCommGroup A] [Module (ZMod 8) A] {C : Corrected p A}
    (R : C.Reduction) (d : ℤ)

include qp in
/-- 次数 d での定数項の像は通常の Chow 群の次数 d の部分群。 -/
theorem reductionImage :
    (C.M d).toAddSubgroup.map R.red = Corrected.chow X d :=
  R.image (resolution p qp) d

/-- 次数公式と主因子の消滅を用いた (K) の核の計算。 -/
theorem reductionKernel (h : C.Formula (resolution p qp) d) :
    (C.M d).toAddSubgroup ⊓ R.red.ker = C.multiples d :=
  h.kernel R

/-- 既存の LM のグラフと補正順像の切断公式から、定数項の誘導する同型を得る。 -/
def reductionEquiv (degree : C.DegreeFormula (resolution p qp) d)
    (law : C.DivisorLaw d) (graph : (images p).GraphInput) :
    (C.M d ⧸ C.vPart d) ≃+ Corrected.chow X d :=
  R.comparison (law.formula degree graph)

end Reduction

/-- 一般ファイバー上の生成元から解消された延長を作る。 -/
theorem spreadResolved [IsIntegral X] {V : Scheme.{0}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (g : P ⟶ X) [LocallyOfFiniteType (g ≫ₛ s)] [QuasiCompact (g ≫ₛ s)]
    (hp : QuasiProjective (g ≫ₛ s)) (q : V ⟶ Spec X.functionField)
    (j : V ⟶ P) (hj : IsPullback j q g (eta X)) (a : Source q) :
    ∃ (c : Source (g ≫ₛ s)) (u : a.Y ⟶ c.Y), IsPullback u a.f c.f j :=
  LM.spreadResolved Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds
    (blowupPreservesQP k) s g (projectiveAmbient_of_qp _ hp) q j hj a

/-- 命題 9 C で必要な補正 Chow 群 M⁵ の延長。 -/
theorem spreadFive [IsIntegral X] {V : Scheme.{0}} {A B : Type*}
    [AddCommGroup A] [Module (ZMod 8) A] [AddCommGroup B] [Module (ZMod 8) B]
    (s : X ⟶ Spec (.of k)) (v : V ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] [LocallyOfFiniteType v] [QuasiCompact v]
    [IsIntegral (total s v)] [IsIntegral (fiber s v)]
    (hs : QuasiProjective s) (hv : QuasiProjective v)
    (C : Corrected (pullback.fst s v ≫ₛ s) A)
    (D : Corrected (pullback.fst (eta X ≫ₛ s) v) B)
    (ρ : A →ₗ[ZMod 8] B) (hρ : Corrected.Compatible C D (incl s v) ρ) (γ : D.M 5) :
    ∃ α : C.M 5, ρ α = γ :=
  Corrected.spreadProduct Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds
    (blowupPreservesQP k) s v (projectiveAmbient_of_qp _ (quasiProjective_product s v hs hv))
    C D ρ hρ 5 γ

/-- 既存の PaperH4 と同じ ModEight.CycleData を構成する。 -/
def cycleData (d : Kap15.CorrectedChow.Inputs) : Kap15.ModEight.CycleData :=
  d.cycleData Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds

/-- 初期生成、一段の幾何学的データ、終端を入力とする。 -/
theorem of_corrected (d : Kap15.CorrectedChow.Inputs) :
    KaplanskyUInvariant.IsUInvariant 15 :=
  Kap15.ModEight.of_cycle_data (cycleData d)

#print axioms Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds
#print axioms resolveGenericFiber
#print axioms extendGraph
#print axioms resolution
#print axioms reductionImage
#print axioms reductionKernel
#print axioms reductionEquiv
#print axioms spreadResolved
#print axioms spreadFive
#print axioms cycleData
#print axioms of_corrected
#check of_corrected

end H4.LM.IAS

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2

theorem h4_of_corrected (d : Kap15.CorrectedChow.Inputs) : H4 :=
  h4_of_cycle_data (_root_.H4.LM.IAS.cycleData d)

theorem fifteen_of_corrected (d : Kap15.CorrectedChow.Inputs) :
    type_of% @KaplanskyUInvariant.u_invariant_values.variants.fifteen :=
  of_last (h4_of_corrected d)

#print axioms h4_of_corrected
#print axioms fifteen_of_corrected
end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
end
