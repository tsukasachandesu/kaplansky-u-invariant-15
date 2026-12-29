import H4GenericDimension

/-!
# Heights and the dimension condition for the cycle pushforward

Apply H4GenericDimension's transcendence-degree computation also to
non-generic points by passing to their reduced integral closures.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.LM H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
namespace H4.Generic.Cycles.ResidueHeight
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {F K L : Type} [Field F] [Field K] [Field L]
    {X Y : Scheme.{0}}

def tr (u : Spec (.of K) ⟶ Spec (.of F)) : Cardinal :=
  letI := (Spec.preimage u).hom.toAlgebra
  Algebra.trdeg F K

theorem tr_finite (p : Spec (.of K) ⟶ Spec (.of F))
    (j : CommRingCat.of K ⟶ CommRingCat.of L) (h : fieldDegree j.hom ≠ 0) :
    tr (Spec.map j ≫ₛ p) = tr p := by
  unfold tr
  rw [Spec.preimage_comp, Spec.preimage_map]
  let := (Spec.preimage p).hom.toAlgebra
  let := j.hom.toAlgebra
  let := (Spec.preimage p ≫ₛ j).hom.toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite K L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  rw [← trdeg_add_eq F K (A := L), trdeg_eq_zero (R := K) (A := L),add_zero]

theorem tr_map (p : Y ⟶ Spec (.of F)) (f : X ⟶ Y) (x : X) (h : residueDegree f x ≠ 0) :
    tr (X.fromSpecResidueField x ≫ₛ f ≫ₛ p) =
      tr (Y.fromSpecResidueField (f x) ≫ₛ p) := by
  rw [← Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    Category.assoc]
  exact tr_finite _ _ h

theorem tr_generic [IsIntegral X] (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] :
    Order.height (genericPoint X) =
      ((tr (X.fromSpecResidueField (genericPoint X) ≫ₛ p)).toNat : ℕ∞) := by
  let j := X.residue (genericPoint X)
  have he : fieldDegree j.hom = 1 :=
    fieldDegree_one_of_surjective _ (X.residue_surjective _)
  have eq : tr (X.fromSpecResidueField (genericPoint X) ≫ₛ p) =
      tr (eta X ≫ₛ p) := by
    rw [Scheme.fromSpecResidueField,Category.assoc]
    exact tr_finite (K := X.functionField) (L := X.residueField (genericPoint X))
      (eta X ≫ₛ p) j (by rw [he]; decide)
  rw [eq]
  have hd := (krullDim_trdeg p).1
  rw [← Order.height_top_eq_krullDim] at hd
  exact WithBot.coe_injective hd

theorem tr_point (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] (x : X) :
    Order.height x = ((tr (X.fromSpecResidueField x ≫ₛ p)).toNat : ℕ∞) := by
  obtain ⟨Z,i,hZ,hi,rfl⟩ := existsIntegralClosure x
  rw [closed_height i, tr_generic (i ≫ₛ p),
    tr_map p i _ (by rw [residueDegree_one];decide)]

theorem height_image (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p]
    (f : Y ⟶ X) [LocallyOfFiniteType f] (y : Y) (h : residueDegree f y ≠ 0) :
    Order.height (f y) = Order.height y := by
  rw [tr_point p, tr_point (f ≫ₛ p),tr_map p f y h]

end H4.Generic.Cycles.ResidueHeight
end
