import H4OpenHeight
import H4GenericResolution
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# 一般ファイバーと全空間の次元差

平坦な前埋め込みで一般点の茎が同型になることと、体の塔の超越次数の加法性を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace H4.LM
open Generic

variable {k K L : Type} [Field k] [Field K] [Field L]
variable {X T Y : Scheme.{0}} [IsIntegral X] [IsIntegral T] [IsIntegral Y]

private def td (m : Spec (.of K) ⟶ Spec (.of k)) : Cardinal :=
  letI := (Spec.preimage m).hom.toAlgebra
  Algebra.trdeg k K

private theorem td_add (m : Spec (.of K) ⟶ Spec (.of k)) (n : Spec (.of L) ⟶ Spec (.of K)) :
    td (n ≫ m) = td m + td n := by
  unfold td
  rw [Spec.preimage_comp]
  let := (Spec.preimage m).hom.toAlgebra
  let := (Spec.preimage n).hom.toAlgebra
  let := (Spec.preimage m ≫ Spec.preimage n).hom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (trdeg_add_eq k K (A := L)).symm

private theorem td_zero (i : CommRingCat.of k ⟶ CommRingCat.of K) [IsIso i] :
    td (Spec.map i) = 0 := by
  unfold td
  rw [Spec.preimage_map]
  let := i.hom.toAlgebra
  have : Algebra.IsIntegral k K :=
    ⟨RingHom.isIntegral_of_surjective i.hom (ConcreteCategory.bijective_of_isIso i).2⟩
  exact trdeg_eq_zero

private theorem ht (p : T ⟶ Spec (.of k)) [LocallyOfFiniteType p] :
    (Order.height (genericPoint T)).toNat = (td (eta T ≫ p)).toNat := by
  have h := (krullDim_trdeg p).1
  rw [← Order.height_top_eq_krullDim] at h
  change (Order.height (⊤ : T)).toNat = _
  rw [WithBot.coe_injective h, ENat.toNat_natCast]
  rfl

theorem flatDominant (j : Y ⟶ T) [Flat j] : IsDominant j := by
  obtain ⟨y, _, hy⟩ := Flat.generalizingMap j (genericPoint_specializes (j (genericPoint Y)))
  refine ⟨fun x => closure_mono (Set.singleton_subset_iff.mpr
    (show genericPoint T ∈ Set.range j from ⟨y, hy⟩)) ?_⟩
  rw [(genericPoint_spec T).def]
  trivial

private theorem isoFieldMap (j : Y ⟶ T) [IsDominant j] [Flat j] [IsPreimmersion j] :
    IsIso (fieldMap j) := by
  have eqIso : ∀ x y : T, ∀ h : x = y, IsIso (T.presheaf.stalkSpecializes
      (specializes_of_eq h)) := by
    rintro x _ rfl
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    infer_instance
  have := eqIso _ _ (generic_image j)
  have := stalkIso j (genericPoint Y)
  unfold fieldMap
  infer_instance

/-- 平坦な前埋め込みで得た一般ファイバー Y の次元を全空間 T と比較する。 -/
theorem generic_dimension (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (p : T ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (q : Y ⟶ Spec X.functionField) [LocallyOfFiniteType q]
    (j : Y ⟶ T) [Flat j] [IsPreimmersion j] (w : j ≫ p = q ≫ eta X ≫ s) :
    (Order.height (genericPoint T)).toNat =
      (Order.height (genericPoint X)).toNat + (Order.height (genericPoint Y)).toNat := by
  have := flatDominant j
  have := isoFieldMap j
  have e : Spec.map (fieldMap j) ≫ eta T ≫ p = (eta Y ≫ q) ≫ eta X ≫ s := by
    rw [← Category.assoc, point_factor, point, Category.assoc, w, Category.assoc]
  have h := congrArg td e
  rw [td_add, td_zero, add_zero, td_add] at h
  rw [ht p, ht s, ht q, h]
  exact Cardinal.toNat_add (krullDim_trdeg s).2 (krullDim_trdeg q).2

#print axioms generic_dimension
end H4.LM
end
