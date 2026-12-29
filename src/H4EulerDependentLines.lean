import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# (ℙ¹⁴)⁶ の従属する六直線の座標体

各列の一点を 1 に正規化する。従属する列を除くと 5 × 14 個の座標が残る。
残りの列を表す一次結合の係数は正規化によって 4 個で足りる。
-/
open scoped IntermediateField.algebraAdjoinAdjoin
namespace H4.Work.T09.GrNumbers.Ordered

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
  (v : Fin 6 → Fin 15 → K) (p : Fin 6 → Fin 15)

theorem dependent_coordinates (unit : ∀ j, v j (p j) = 1)
    (dep : ¬ LinearIndependent K v) :
    ∃ S : Finset K, S.card ≤ 74 ∧
      ∀ j r, v j r ∈ IntermediateField.adjoin k (S : Set K) := by
  classical
  rw [linearIndependent_iff_notMem_span] at dep
  push Not at dep
  obtain ⟨i,hi⟩ := dep
  let I := Finset.univ.erase i
  have mem : v i ∈ Submodule.span K (v '' (I : Set (Fin 6))) := by
    simpa [I,Finset.coe_erase] using hi
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at mem
  obtain ⟨c,hc⟩ := mem
  have eq (r : Fin 15) : ∑ j ∈ I, c j * v j r = v i r := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc r
  have top := (eq (p i)).trans (unit i)
  obtain ⟨b,hb,hn⟩ : ∃ b ∈ I, v b (p i) ≠ 0 := by
    by_contra! h
    exact one_ne_zero (top.symm.trans (Finset.sum_eq_zero fun j hj => by rw [h j hj,mul_zero]))
  let row := fun j => (Finset.univ.erase (p j)).image (v j)
  let S := I.biUnion row ∪ (I.erase b).image c
  have size : I.card = 5 := by simp [I]
  have rows : (I.biUnion row).card ≤ I.card * 14 := by
    apply Finset.card_biUnion_le_card_mul
    intro j _
    exact Finset.card_image_le.trans (by simp)
  have count : S.card ≤ 74 := by
    apply (Finset.card_union_le _ _).trans
    have rest : ((I.erase b).image c).card ≤ 4 :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hb,size])
    omega
  let E := IntermediateField.adjoin k (S : Set K)
  have entry {j : Fin 6} (hj : j ∈ I) (r : Fin 15) : v j r ∈ E := by
    by_cases h : r = p j
    · rw [h,unit]; exact E.one_mem
    apply IntermediateField.subset_adjoin
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨j,hj,Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)⟩)
  have coeff {j} (hj : j ∈ I.erase b) : c j ∈ E :=
    IntermediateField.subset_adjoin _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem c hj))
  have pivot : c b ∈ E := by
    rw [← Finset.add_sum_erase _ _ hb] at top
    rw [show c b = (1 - ∑ j ∈ I.erase b, c j * v j (p i)) / v b (p i)
          from (eq_div_iff hn).mpr (eq_sub_of_add_eq top)]
    apply E.div_mem _ (entry hb _)
    apply E.sub_mem E.one_mem
    exact E.sum_mem fun j hj => E.mul_mem (coeff hj) (entry (Finset.mem_erase.mp hj).2 _)
  refine ⟨S,count,fun j r => ?_⟩
  by_cases h : j = i
  · rw [h,← eq]
    refine E.sum_mem fun l hl => E.mul_mem ?_ (entry hl r)
    by_cases e : l = b
    · exact e.symm ▸ pivot
    exact coeff (Finset.mem_erase.mpr ⟨e,hl⟩)
  exact entry (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩) _

theorem dependent_trdeg (unit : ∀ j, v j (p j) = 1)
    (dep : ¬ LinearIndependent K v) :
    Algebra.trdeg k (IntermediateField.adjoin k {x | ∃ j r, v j r = x}) ≤ 74 := by
  obtain ⟨S,hs,h⟩ := dependent_coordinates k v p unit dep
  have le : IntermediateField.adjoin k {x | ∃ j r, v j r = x} ≤
      IntermediateField.adjoin k (S : Set K) := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,r,rfl⟩
    exact h j r
  let f := IntermediateField.inclusion le
  refine (trdeg_le_of_injective f f.injective).trans ?_
  let E := IntermediateField.adjoin k (S : Set K)
  let T := E.val ⁻¹' (S : Set K)
  have img : E.val '' T = (S : Set K) := by
    apply Set.image_preimage_eq_of_subset
    exact fun x hx => ⟨⟨x,IntermediateField.subset_adjoin k _ hx⟩,rfl⟩
  have top : IntermediateField.adjoin k T = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map,img,← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have alg : Algebra.IsAlgebraic (Algebra.adjoin k T) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [top]
    infer_instance
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k T).trans ?_
  have card : Cardinal.mk T = Cardinal.mk (S : Set K) := by
    rw [← img]
    exact (Cardinal.mk_image_eq (f := ⇑E.val) (s := T) E.val.injective).symm
  rw [card,Finset.coe_sort_coe,Cardinal.mk_coe_finset]
  exact_mod_cast hs

#check dependent_trdeg
#print axioms dependent_coordinates
#print axioms dependent_trdeg

end H4.Work.T09.GrNumbers.Ordered
