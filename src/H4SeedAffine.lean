import H4ChowUFD
import H4LowDegrees

/-!
# 正の余次元でのアフィン空間とその局所化

H4AffineSpaceTwo の座標を一つずつ除く議論を全余次元に拡張する。
閉ファイバーの一般点に限って主イデアル定理を用いる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped nonZeroDivisors
namespace H4.Generic.Cycles.Low
open Product Kap15.H4Coordinates.Cuts
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def PositiveZero (T : Scheme.{0}) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ t : T, Order.coheight t = d → prime 0 t = 0

variable {U T : Scheme.{0}}

theorem PositiveZero.restrict (h : PositiveZero T) (j : U ⟶ T)
    [IsPreimmersion j] [Flat j] : PositiveZero U := by
  intro d hd t ht
  rw [← openChow_prime j, h d hd _ ((flat_preimmersion_height j t).trans ht), map_zero]

theorem PositiveZero.equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : PositiveZero (Spec (.of B))) : PositiveZero (Spec (.of A)) :=
  h.restrict (Scheme.Spec.mapIso e.toCommRingCatIso.op).inv

theorem PositiveZero.degree_eq (h : PositiveZero T) (m : ℤ) {d : ℕ} (hd : 0 < d) :
    degree T m d = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨z,hz,rfl⟩
  refine of_primes _ z fun t ht => ?_
  change reduce m (prime 0 t) = 0
  rw [h d hd t (hz t ht), map_zero]

private theorem divisor {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] (u : A) (hu : u ≠ 0)
    [IsDomain (A ⧸ Ideal.span {u})]
    (hf : PositiveZero (Spec (.of (A ⧸ Ideal.span {u}))))
    (y : Spec (.of A)) (hm : u ∈ y.asIdeal) : prime 0 y = 0 := by
  let I := Ideal.span {u}
  let B := A ⧸ I
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hI : I ≤ y.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  have hr : y ∈ Set.range j := by
    change y ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    exact hI
  obtain ⟨x,rfl⟩ := hr
  by_cases e : x = genericPoint (Spec (.of B))
  · apply factorial_one
    have nn : ¬ IsUnit u := fun h => (j x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm h)
    rw [← idealHeight_eq_coheight, e, genericPoint_eq_bot_of_affine]
    change (Ideal.comap (Ideal.Quotient.mk I) ⊥).height = 1
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hu) nn
  · have fin : Order.coheight x ≠ ⊤ := by
      rw [← idealHeight_eq_coheight]
      exact Ideal.height_ne_top_of_isPrime
    obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp fin
    have pos : 0 < d := by
      have hp := Order.coheight_pos_of_lt_top (strict_generic e)
      rw [← hd] at hp
      exact_mod_cast hp
    have eq : closedPush j 0 (prime 0 x) = prime 0 (j x) := closedPush_single _ _ _ _
    rw [← eq,hf d pos x hd.symm,map_zero]

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem step {k : Type} [Field k] {n : ℕ}
    (ih : ∀ (L : Type) [Field L], PositiveZero (Spec (.of (MvPolynomial (Fin n) L)))) :
    PositiveZero (Spec (.of (MvPolynomial (Fin n) (Polynomial k)))) := by
  let D := Polynomial k
  let A := MvPolynomial (Fin n) D
  let B := MvPolynomial (Fin n) (FractionRing D)
  let S := (nonZeroDivisors D).map (C (σ := Fin n))
  have : Algebra.FiniteType k A :=
    Algebra.FiniteType.trans (R := k) (S := D) (A := A) inferInstance inferInstance
  let j := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have : IsPreimmersion j := IsPreimmersion.of_isLocalization S
  have : Flat j := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S))
  let v := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : LocallyOfFiniteType v := by
    unfold v
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  intro d hd y hy
  refine prime_mem_of_open j (graded_of_finiteType v)
    (⊥ : AddSubgroup (CH (Spec (.of A)) 0)) ?_ (ih _ d hd) y hy
  intro z _ he
  change z ∉ Set.range (PrimeSpectrum.comap (algebraMap A B)) at he
  rw [PrimeSpectrum.localization_comap_range B S] at he
  change ¬ Disjoint (S : Set A) (z.asIdeal : Set A) at he
  obtain ⟨_,⟨q,hq,rfl⟩,hm⟩ := Set.not_disjoint_iff.mp he
  let P := z.asIdeal.comap (C (σ := Fin n) (R := D))
  have hn : P ≠ ⊥ := fun e => nonZeroDivisors.ne_zero hq
    (show q ∈ (⊥ : Ideal D) from e ▸ (show q ∈ P from hm))
  obtain ⟨p,hp,pr⟩ := (show P.IsPrime from inferInstance).exists_mem_prime_of_ne_bot hn
  let I := Ideal.span {p}
  have : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible pr.irreducible
  let := Ideal.Quotient.field I
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).trans
    (algebraTensorAlgEquiv D (D ⧸ I))
  have eq : I.map (algebraMap D A) = Ideal.span {C p} := by
    rw [show I = Ideal.span {p} from rfl, Ideal.map_span, Set.image_singleton]
    rfl
  have hf := PositiveZero.equiv e.toRingEquiv (ih _)
  have hd' := e.injective.isDomain e
  rw [eq] at hf hd'
  exact divisor (C p) ((map_ne_zero_iff _ (C_injective _ _)).mpr pr.ne_zero) hf z hp

theorem positiveZero_affine (k : Type) [Field k] (n : ℕ) :
    PositiveZero (Spec (.of (MvPolynomial (Fin n) k))) := by
  induction n generalizing k with
  | zero =>
    apply PositiveZero.equiv (isEmptyRingEquiv k (Fin 0))
    intro d hd y hy
    rw [Subsingleton.elim y (genericPoint (Spec (.of k))), Curve.generic_height] at hy
    exact (hd.ne (by exact_mod_cast hy)).elim
  | succ n ih =>
    let e := (renameEquiv k (_root_.finSuccEquiv n)).trans (optionEquivRight k (Fin n))
    exact PositiveZero.equiv e.toRingEquiv (step ih)

theorem positiveZero_localization {ι k : Type} [Finite ι] [Field k]
    (S : Submonoid (MvPolynomial ι k)) (B : Type) [CommRing B]
    [Algebra (MvPolynomial ι k) B] [IsLocalization S B] :
    PositiveZero (Spec (.of B)) := by
  let := Fintype.ofFinite ι
  have h := PositiveZero.equiv (renameEquiv k (Fintype.equivFin ι)).toRingEquiv
    (positiveZero_affine k _)
  let j := Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial ι k) B))
  have : IsPreimmersion j := IsPreimmersion.of_isLocalization S
  have : Flat j := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S))
  exact h.restrict j

#print axioms positiveZero_localization
end H4.Generic.Cycles.Low
end
