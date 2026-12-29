import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
import H4Work03ProperNorm

/-! # 準コンパクトな模型での整数サイクルと固有順像
有理同値で割る前に、Stacks の各次元成分を H4 の有限和へ送る。
H4 の通常ビルドとは別に check-stacks433.ps1 で検査する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Chow
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.LogModel
namespace H4.Stacks433
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

variable {X Y : Scheme.{0}}

def finiteCycles (X : Scheme.{0}) [CompactSpace X] : AlgebraicCycle X ℤ ≃+ Z X where
  toFun c := Finsupp.ofSupportFinite c (by
    have h := c.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ
    simpa only [Set.univ_inter,Function.locallyFinsuppWithin.toFun_eq_coe] using h)
  invFun z := {
    toFun := z
    supportWithinDomain' := Set.subset_univ _
    supportLocallyFiniteWithinDomain' := fun _ _ =>
      ⟨Set.univ,Filter.univ_mem,by rw [Set.univ_inter]; exact z.hasFiniteSupport⟩ }
  left_inv _ := Function.locallyFinsuppWithin.ext fun _ => rfl
  right_inv _ := Finsupp.ext fun _ => rfl
  map_add' _ _ := Finsupp.ext fun _ => rfl

variable (C : ChowSituation.{0})

def graded (s : X ⟶ C.S) (d : ℤ) : AddSubgroup (Z X) where
  carrier := {z | ∀ x : X, z x ≠ 0 → relativeDimension C.dimensionFunction s x = d}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy t ht
    by_cases e : x t = 0
    · exact hy _ (by simpa [e] using ht)
    exact hx _ e
  neg_mem' := by intro x hx t ht; exact hx _ (by simpa using ht)

def cycles [CompactSpace X] (s : X ⟶ C.S) [LocallyOfFiniteType s] (d : ℤ) :
    CycleGroup C s d ≃+ graded C s d where
  toFun c := ⟨finiteCycles X c.val,(mem_cyclesOfDimension_iff_forall_point C s d c.val).mp c.property⟩
  invFun z := ⟨(finiteCycles X).symm z.val,
    (mem_cyclesOfDimension_iff_forall_point C s d _).mpr z.property⟩
  left_inv c := Subtype.ext ((finiteCycles X).symm_apply_apply c.val)
  right_inv z := Subtype.ext ((finiteCycles X).apply_symm_apply z.val)
  map_add' _ _ := Subtype.ext (map_add (finiteCycles X) _ _)

theorem dim_eq (s : Y ⟶ C.S) (f : X ⟶ Y) (x : X) (h : f.residueDegree x ≠ 0) :
    relativeDimension C.dimensionFunction (f ≫ₘ s) x =
      relativeDimension C.dimensionFunction s (f x) := by
  unfold relativeDimension
  rw [Scheme.residueFieldMap_comp]
  let := (s.residueFieldMap (f x)).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  let := (s.residueFieldMap (f x) ≫ₘ f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower (C.S.residueField (s (f x))) (Y.residueField (f x))
      (X.residueField x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  have ht := trdeg_add_eq (C.S.residueField (s (f x))) (Y.residueField (f x))
    (A:=X.residueField x)
  rw [trdeg_eq_zero (R:=Y.residueField (f x)) (A:=X.residueField x),add_zero] at ht
  exact congrArg (fun n : Cardinal => C.dimensionFunction (s (f x)) + (n.toNat : ℤ)) ht.symm

theorem proper [CompactSpace X] [CompactSpace Y] {k : Type} [Field k]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] (s : Y ⟶ C.S) [LocallyOfFiniteType s]
    (f : X ⟶ Y) [IsProper f] (d : ℤ) (z : CycleGroup C (f ≫ₘ s) d) :
    (cycles C s d (properPushforward C (f ≫ₘ s) s f rfl d z)).val =
      directImage f (cycles C (f ≫ₘ s) d z).val := by
  ext y
  rw [Work.T03.push_apply p f]
  change (properPushforward C (f ≫ₘ s) s f rfl d z).val y = _
  rw [properPushforward_apply]
  apply finsum_congr
  intro x
  by_cases h : f.residueDegree x = 0
  · simp [h]
  · simp only [dim_eq C s f x h,↓reduceIte]
    rfl

theorem degree_coeff [CompactSpace X] {k : Type} [Field k]
    (s : Spec (.of k) ⟶ C.S) [LocallyOfFiniteType s]
    (p : X ⟶ Spec (.of k)) [IsProper p] (hp : DivisorCriterion p)
    (z : CycleGroup C (p ≫ₘ s) 0) (y : Spec (.of k)) :
    (properPushforward C (p ≫ₘ s) s p rfl 0 z).val y =
      cycleDegree p hp (cl 0 (cycles C (p ≫ₘ s) 0 z).val) := by
  let a := (cycles C (p ≫ₘ s) 0 z).val
  change (cycles C s 0 (properPushforward C (p ≫ₘ s) s p rfl 0 z)).val y = _
  rw [proper C (𝟙 _) s p,Work.T03.push_apply (𝟙 _) p]
  have e : p.base ⁻¹' ({y} : Set (Spec (.of k))) = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  refine Eq.trans ?_ (cycleDegree_sum p hp a).symm
  rw [e,finsum_mem_univ,finsum_eq_sum_of_support_subset _ (s:=a.support) ?_]
  · apply Finset.sum_congr rfl
    intro x _
    exact mul_comm _ _
  · intro x hx
    by_contra h
    apply hx
    change a x * (p.residueDegree x : ℤ) = 0
    rw [Finsupp.notMem_support_iff.mp h,zero_mul]

#print axioms cycles
#print axioms proper
#print axioms degree_coeff
#print axioms H4.Work.T03.push_ord
end H4.Stacks433
end
