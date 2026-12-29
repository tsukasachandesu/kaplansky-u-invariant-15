import H4QuadraticLift

/-! The double of a prime cycle is the pushforward of a cycle
rationally equivalent to zero over the explicit quadratic extension. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts.Pencil
open H4.Generic.Cycles H4.Generic.Cycles.Product
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {n : ℕ}

def projection (F E A : Type) [Field F] [Field E] [CommRing A] [Algebra F E] [Algebra F A] :
    Spec (.of (E ⊗[F] A)) ⟶ Spec (.of A) :=
  (pullbackSpecIso F E A).inv ≫ₛ pullback.snd _ _

theorem double_lift {E A : Type} [Field E] [CommRing A] [Algebra F E] [Algebra F A]
    [FiniteDimensional F E] (h : Module.finrank F E = 2) (y : Spec (.of A)) :
    ∃ (x : Spec (.of (E ⊗[F] A))) (m : ℤ), Order.coheight x = Order.coheight y ∧
      pushCycle (projection F E A) (Finsupp.single x m) = Finsupp.single y 2 := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap F E))
  let v := Spec.map (CommRingCat.ofHom (algebraMap F A))
  have : Flat g := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : IsFinite g := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  obtain ⟨p,hp,m,hm⟩ := lift_degree_two v h y
  let e := pullbackSpecIso F E A
  refine ⟨e.hom p,m,?_,?_⟩
  · rw [coheight_eq_of_isOpenImmersion,
      H4.Orthogonal.BigCell.coheight_flat_quasiFinite (pullback.snd g v),hp]
  · have he : e.hom ≫ₛ projection F E A = pullback.snd g v := by
      unfold projection
      exact e.hom_inv_id_assoc _
    have hd : residueDegree (projection F E A) (e.hom p) = residueDegree (pullback.snd g v) p := by
      rw [← he,residueDegree_comp,residueDegree_one e.hom,mul_one]
    rw [pushCycle_single,hd,← Scheme.Hom.comp_apply,he,hp,← Nat.cast_mul,← hm]
    simp

variable [CharZero F]

theorem quadratic_relation (c : F) (b : Fin (n+7) → F) (hb : Aniso b)
    (y : Spec (.of (Model c b))) (hy : Order.coheight y = 2) :
    letI := root_irreducible b hb
    ∃ z ∈ relations (Spec (.of (PairField b ⊗[F] Model c b))) 0,
      pushCycle (projection F (PairField b) (Model c b)) z = Finsupp.single y 2 := by
  have := root_irreducible b hb
  obtain ⟨h,hzero⟩ := quadratic_vanishing c b hb
  obtain ⟨x,m,hx,he⟩ := double_lift h y
  refine ⟨Finsupp.single x m,?_,he⟩
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change cl 0 (Finsupp.single x m) = 0
  rw [cl_single,hzero x (hx.trans hy),smul_zero]

theorem two_smul_of_divisor (c : F) (b : Fin (n+7) → F) (hb : Aniso b)
    (hf : letI := root_irreducible b hb
          DivisorCriterion (projection F (PairField b) (Model c b)))
    (m : ℤ) (x : CH (Spec (.of (Model c b))) m)
    (hx : x ∈ degree _ m 2) : (2 : ℤ) • x = 0 := by
  have := root_irreducible b hb
  obtain ⟨z,hz,rfl⟩ := hx
  let P := (2 : ℤ) • AddMonoidHom.id (CH (Spec (.of (Model c b))) m)
  change cl m z ∈ P.ker
  refine Low.of_primes _ _ fun y hy => ?_
  obtain ⟨w,hw,he⟩ := quadratic_relation c b hb y (hz y hy)
  have hr := hf.respect _ 0 hw
  rw [AddSubgroup.mem_comap,he] at hr
  have eq : cl m (Finsupp.single y 2) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (relations_zero_le m hr)
  rw [cl_single] at eq
  exact eq

/-- For this application the only descent property used is preservation
of principal relations by the projection from the quadratic extension.
Under this hypothesis it suffices to compute the affine group modulo two. -/
theorem vanishing_iff_mod_two (c : F) (b : Fin (n+7) → F) (hb : Aniso b)
    (hf : letI := root_irreducible b hb
          DivisorCriterion (projection F (PairField b) (Model c b))) :
    AffineTwoZero (Spec (.of (Model c b))) ↔ degree (Spec (.of (Model c b))) 2 2 = ⊥ := by
  refine ⟨fun h => degree_two_zero h 2, ?_⟩
  intro h y hy
  have := (factorial c b (anisotropic_coeff_ne_zero b hb)).1
  let v := Spec.map (CommRingCat.ofHom (algebraMap F (Model c b)))
  have : LocallyOfFiniteType v := by
    unfold v
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hu := uniform_of_dimension_formula (Low.graded_of_finiteType v)
  have hm (m : ℤ) : prime m y ∈ degree _ m 2 :=
    ⟨_,Low.single_hom (k := 2) (by simpa using hy),rfl⟩
  have hr : reduce 2 (prime 0 y) = 0 := by
    have hmem := hm 2
    rw [h] at hmem
    exact hmem
  obtain ⟨z,hz,he⟩ := (reduce_exact_degree hu 2 _ (hm 0)).mp hr
  exact he.trans (two_smul_of_divisor c b hb hf 0 z hz)

#print axioms vanishing_iff_mod_two
#print axioms quadratic_relation
#print axioms two_smul_of_divisor
end Kap15.H4Coordinates.Cuts.Pencil
end
