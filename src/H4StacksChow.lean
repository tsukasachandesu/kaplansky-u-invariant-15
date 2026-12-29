import H4StacksCycles
import H4Work03Proper
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalenceDefs

/-! # Stacks の整数 Chow 群から H4 の整数 Chow 群への写像
固定次元の局所有限な主因子の族を H4 の有限和で処理する。
固有順像の降下は H4 側の定理を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow TopologicalSpace
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
open H4.Work.T03
namespace H4.Stacks433
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {k : Type} [Field k] {X Y : Scheme.{0}}
    (C : ChowSituation.{0}) [CompactSpace X] [CompactSpace Y]

theorem class_push (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (s : Y ⟶ C.S) (f : X ⟶ Y) [IsProper f] [QuasiCompact (f ≫ₘ p)]
    (z : AlgebraicCycle X ℤ) :
    cl 0 (finiteCycles Y (AlgebraicCycle.map f
      (relativeDimension C.dimensionFunction (f ≫ₘ s)) (relativeDimension C.dimensionFunction s) z)) =
      properPush f (criterion p f) 0 (cl 0 (finiteCycles X z)) := by
  have e : finiteCycles Y (AlgebraicCycle.map f
      (relativeDimension C.dimensionFunction (f ≫ₘ s)) (relativeDimension C.dimensionFunction s) z) =
      directImage f (finiteCycles X z) := by
    ext y
    rw [push_apply p f]
    change AlgebraicCycle.map _ _ _ z y = _
    simp only [AlgebraicCycle.map,Function.locallyFinsupp.map_apply,AlgebraicCycle.mapCoeff]
    apply finsum_congr
    intro x
    by_cases h : f.residueDegree x = 0
    · simp [h]
    · simp only [dim_eq C s f x h,↓reduceIte]
      rfl
  rw [e,directImage_eq_pushCycle f (fun t h => (ResidueHeight.height_image p f t
    (Nat.ne_of_gt ((fieldDegree_pos_iff _).mpr h))).symm)]
  rfl

variable (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (s : X ⟶ C.S) [LocallyOfFiniteType s] (d : ℤ)

include p in
theorem principal_zero (V : X.IdealSheafData) (hV : IsIntegral V.subscheme)
    (g : (rationalFunctions V.subscheme)ˣ) :
    cl 0 (finiteCycles X (principalDivisorPushforward C s V hV g)) = 0 := by
  have := QuasiCompact.compactSpace_of_compactSpace V.subschemeι
  have := LocallyOfFiniteType.isLocallyNoetherian (V.subschemeι ≫ₘ p)
  let e := (rationalFunctionsEquivFunctionField V.subscheme).1
  let u := Units.map e.toMonoidHom g
  let z := finiteCycles V.subscheme (principalCycle V.subscheme u.val)
  have hd : DivOf (genericPoint V.subscheme) u z :=
    (divOf_iff_ord (V.subschemeι ≫ₘ p) u z).mpr (fun _ => rfl)
  have hc : cl 0 z = 0 := cl_principal 0 ⟨_,u.val,u.isUnit,hd⟩
  exact (class_push C p s V.subschemeι (principalCycle V.subscheme u.val)).trans
    ((congrArg (properPush V.subschemeι (criterion p V.subschemeι) 0) hc).trans (map_zero _))

def onCycles : CycleGroup C s d →+ CH X 0 :=
  (cl 0).comp ((finiteCycles X).toAddMonoidHom.comp (cyclesOfDimension C s d).subtype)

include p in
theorem relation (z : CycleGroup C s d) (hz : z ∈ rationalEquivalences C s d) :
    onCycles C s d z = 0 := by
  classical
  obtain ⟨J,V,hV,_,hl,g,hg⟩ := hz
  have fin := hl.finite_nonempty_inter_compact isCompact_univ
  have all : (Set.univ : Set J).Finite := by
    apply fin.subset
    intro j _
    have := hV j
    have mem : (V j).subschemeι (genericPoint (V j).subscheme) ∈ ((V j).support : Set X) := by
      rw [← (V j).range_subschemeι]
      exact Set.mem_range_self _
    exact ⟨_,mem,Set.mem_univ _⟩
  have : Finite J := Set.finite_univ_iff.mp all
  let : Fintype J := Fintype.ofFinite J
  have e : z.val = ∑ j, principalDivisorPushforward C s (V j) (hV j) (g j) := by
    apply Function.locallyFinsuppWithin.ext
    intro x
    rw [hg,principalDivisorFamilyCoefficient,finsum_eq_sum_of_fintype]
    rw [Function.locallyFinsuppWithin.coe_sum,Finset.sum_apply]
  change cl 0 (finiteCycles X z.val) = 0
  rw [e,map_sum,map_sum]
  exact Finset.sum_eq_zero fun j _ => principal_zero C p s _ (hV j) (g j)

def toH4 (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] :
    chowGroup C s d →+ CH X 0 :=
  QuotientAddGroup.lift (rationalEquivalences C s d) (onCycles C s d)
    (fun z hz => relation C p s d z hz)

theorem push_commutes (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (t : Y ⟶ C.S) [LocallyOfFiniteType t] (f : X ⟶ Y) [IsProper f]
    (z : CycleGroup C (f ≫ₘ t) d) :
    toH4 C t d q (QuotientAddGroup.mk (properPushforward C (f ≫ₘ t) t f rfl d z)) =
      properPush f (criterion q f) 0
        (toH4 C (f ≫ₘ t) d (f ≫ₘ q) (QuotientAddGroup.mk z)) :=
  class_push C q t f z.val

/-- 零次元 Chow 群上に H4 の次数を移す。主因子の消滅に追加仮定はない。 -/
def degreeZero (t : Spec (.of k) ⟶ C.S) [LocallyOfFiniteType t]
    (q : X ⟶ Spec (.of k)) [IsProper q] : chowGroup C (q ≫ₘ t) 0 →+ ℤ :=
  (cycleDegree q (criterion (𝟙 _) q)).comp (toH4 C (q ≫ₘ t) 0 q)

theorem degreeZero_mk (t : Spec (.of k) ⟶ C.S) [LocallyOfFiniteType t]
    (q : X ⟶ Spec (.of k)) [IsProper q] (z : CycleGroup C (q ≫ₘ t) 0)
    (y : Spec (.of k)) :
    degreeZero C t q (QuotientAddGroup.mk z) =
      (properPushforward C (q ≫ₘ t) t q rfl 0 z).val y :=
  (degree_coeff C t q (criterion (𝟙 _) q) z y).symm

#print axioms class_push
#print axioms principal_zero
#print axioms toH4
#print axioms push_commutes
#print axioms degreeZero_mk
end H4.Stacks433
end
