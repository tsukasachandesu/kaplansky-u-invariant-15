import H4QuadraticVanishing
import H4SplitPoint

/-! Degree two on prime cycles by lifting a residue point.
The lift uses a field quotient of the fibre algebra and works whether
the quadratic extension splits over the residue field or stays a field. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts.Pencil
open H4.Generic.Cycles
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

private theorem residue_base {K : Type} [Field K] (y : Spec (.of K)) :
    fieldDegree (Spec.preimage ((Spec (.of K)).fromSpecResidueField y)).hom = 1 := by
  let X := Spec (.of K)
  obtain ⟨⟨x,i⟩,hi⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective (𝟙 X)
  change Spec.map i ≫ₛ X.fromSpecResidueField x = 𝟙 X at hi
  rw [Subsingleton.elim y x]
  let j := Spec.preimage (X.fromSpecResidueField x)
  have e : i ≫ₛ j = 𝟙 _ := by
    rw [← Spec.map_inj, Spec.map_comp, Spec.map_preimage, Spec.map_id]
    exact (cancel_mono (X.fromSpecResidueField x)).mp (by rw [Category.assoc,hi,
      Category.comp_id,Category.id_comp])
  exact fieldDegree_one_of_surjective j.hom fun z => ⟨i z,congrArg (fun f => f.hom z) e⟩

theorem residue_degree_spec {K L : Type} [Field K] [Field L] (i : K →+* L)
    (y : Spec (.of L)) :
    residueDegree (Spec.map (CommRingCat.ofHom i)) y = fieldDegree i := by
  let f := Spec.map (CommRingCat.ofHom i)
  have h := congrArg Spec.preimage (f.SpecMap_residueFieldMap_fromSpecResidueField y)
  rw [Spec.preimage_comp,Spec.preimage_map,Spec.preimage_comp] at h
  have e := congrArg (fun j => fieldDegree j.hom) h
  change fieldDegree ((f.residueFieldMap y).hom.comp
      (Spec.preimage ((Spec (.of K)).fromSpecResidueField (f y))).hom) =
    fieldDegree ((Spec.preimage ((Spec (.of L)).fromSpecResidueField y)).hom.comp
      (Spec.preimage f).hom) at e
  rw [fieldDegree_comp,fieldDegree_comp,residue_base,residue_base,one_mul,mul_one] at e
  unfold f at e
  rw [Spec.preimage_map] at e
  exact e

variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem degree_algebra (K L : Type) [Field K] [Field L] [Algebra K L] :
    fieldDegree (algebraMap K L) = Module.finrank K L := by
  unfold fieldDegree
  rw [toAlgebra_algebraMap]

private theorem fibre_quotient (h : Module.finrank F E = 2)
    (K : Type) [Field K] [Algebra F K] :
    ∃ (L : Type) (_ : Field L) (j : K →+* L) (i : E →+* L),
      j.comp (algebraMap F K) = i.comp (algebraMap F E) ∧ fieldDegree j ∣ 2 := by
  let A := K ⊗[F] E
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let L := A ⧸ m
  let : Field L := Ideal.Quotient.field m
  let π := Ideal.Quotient.mkₐ K m
  let i : E →+* L := π.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨L, inferInstance, algebraMap K L, i, ?_, ?_⟩
  · ext t
    change algebraMap K L (algebraMap F K t) = π (1 ⊗ₜ[F] algebraMap F E t)
    refine (π.commutes _).symm.trans (congrArg π ?_)
    exact (Algebra.TensorProduct.includeRight.commutes t).symm
  · rw [degree_algebra]
    have e : Module.finrank K A = 2 := by
      unfold A
      rw [Module.finrank_baseChange,h]
    have le : Module.finrank K L ≤ Module.finrank K A :=
      LinearMap.finrank_le_finrank_of_surjective (show Function.Surjective π.toLinearMap from Ideal.Quotient.mk_surjective)
    have pos : 0 < Module.finrank K L := Module.finrank_pos
    rcases (show Module.finrank K L = 1 ∨ Module.finrank K L = 2 by omega) with g|g <;> simp [g]


/-- A point over y can be chosen with residue degree dividing two. -/
theorem lift_degree_two {Y : Scheme.{0}} (v : Y ⟶ Spec (.of F))
    (h : Module.finrank F E = 2) (y : Y) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap F E))
    ∃ x : ↥(pullback g v : Scheme.{0}), pullback.snd g v x = y ∧ residueDegree (pullback.snd g v) x ∣ 2 := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap F E))
  let a := Y.fromSpecResidueField y
  let K := Y.residueField y
  let := (Spec.preimage (a ≫ₛ v)).hom.toAlgebra
  obtain ⟨L,_,j,i,e,hd⟩ := fibre_quotient h K
  let u := Spec.map (CommRingCat.ofHom i)
  let w := Spec.map (CommRingCat.ofHom j)
  have eq : u ≫ₛ g = (w ≫ₛ a) ≫ₛ v := by
    rw [Category.assoc,← Spec.map_preimage (a ≫ₛ v)]
    unfold u g w
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext e.symm)
  let t := pullback.lift u (w ≫ₛ a) eq
  let z : Spec (.of L) := default
  have ht : t ≫ₛ pullback.snd g v = w ≫ₛ a := pullback.lift_snd ..
  refine ⟨t z, ?_, dvd_trans ⟨residueDegree t z,?_⟩ hd⟩
  · rw [← Scheme.Hom.comp_apply,ht,Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _
  · rw [← residueDegree_comp,ht,residueDegree_comp,residueDegree_one,one_mul]
    exact (residue_degree_spec j z).symm

end Kap15.H4Coordinates.Cuts.Pencil
end
