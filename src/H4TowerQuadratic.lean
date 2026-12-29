import H4QuadraticPush
import H4Work03Proper

/-! # 二次拡大からの順像と余次元 2

射影は有限なので、主因子の降下には H4.Work.T03.criterion を使える。
アフィン切片の余次元 2 の群は、任意の係数で 2 倍すると消える。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts.Pencil
open H4.Generic.Cycles H4.Generic.Cycles.Product QuadricCycle.Chart
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] {n : ℕ}

theorem finite_projection (E A : Type) [Field E] [CommRing A] [Algebra F E]
    [Algebra F A] [FiniteDimensional F E] :
    IsFinite (projection F E A) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap F E))
  have : IsFinite g := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  unfold projection
  infer_instance

theorem projection_criterion (E A : Type) [Field E] [CommRing A] [Algebra F E]
    [Algebra F A] [FiniteDimensional F E] [Algebra.FiniteType F A] :
    DivisorCriterion (projection F E A) := by
  let v := Spec.map (CommRingCat.ofHom (algebraMap F A))
  have : LocallyOfFiniteType v := by
    unfold v
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have := finite_projection (F:=F) E A
  exact H4.Work.T03.criterion v _

variable [CharZero F]

theorem affine_double (c : F) (b : Fin (n+7) → F) (hb : ∀ i, b i ≠ 0)
    (m : ℤ) (x : CH (Spec (.of (Model c b))) m)
    (hx : x ∈ degree _ m 2) : (2 : ℤ) • x = 0 := by
  by_cases ha : Aniso b
  · apply two_smul_of_divisor c b ha _ m x hx
    have := root_irreducible b ha
    exact projection_criterion (F:=F) _ _
  · rw [degree_two_zero (isotropic_zero c b hb ha) m] at hx
    rw [show x = 0 from hx,smul_zero]

theorem affine_mod_two_iff (c : F) (b : Fin (n+7) → F) (hb : Aniso b) :
    AffineTwoZero (Spec (.of (Model c b))) ↔ degree (Spec (.of (Model c b))) 2 2 = ⊥ := by
  apply vanishing_iff_mod_two c b hb
  have := root_irreducible b hb
  exact projection_criterion (F:=F) _ _

#print axioms projection_criterion
#print axioms affine_double
#print axioms affine_mod_two_iff

/-- 元の射影二次超曲面の第一アフィン開に戻す。 -/
theorem first_double (a : Fin (n+8) → F) (ha : ∀ i, a i ≠ 0) (m : ℤ)
    (x : CH (firstAffine a) m) (hx : x ∈ degree _ m 2) : (2 : ℤ) • x = 0 := by
  let j := (Scheme.Spec.mapIso (chartEquiv a).toRingEquiv.toCommRingCatIso.op).inv
  obtain ⟨w,hw,rfl⟩ := hx
  change cl m w ∈ ((2 : ℤ) • AddMonoidHom.id (CH (firstAffine a) m)).ker
  apply Low.of_primes
  intro t ht
  change (2 : ℤ) • prime m t = 0
  rw [← Low.openChow_prime j]
  refine (map_zsmul (Low.openChow j m) (2:ℤ) (prime m (j t))).symm.trans ?_
  have hyt : Order.coheight (j t) = 2 := by rw [coheight_eq_of_isOpenImmersion]; exact hw t ht
  rw [affine_double (a 0) (tail a) (fun i => ha i.succ) m (prime m (j t))
    ⟨_,Low.single_hom (k:=2) (by simpa using hyt),rfl⟩,map_zero]

#print axioms first_double
end Kap15.H4Coordinates.Cuts.Pencil
end
