import H4AffineSquare
import H4BoundarySquare

/-!
# 余次元 2 の消滅を局所化で調べる

消した素因子が一意分解整域のスペクトルなら、その上の余次元 1 の
サイクルは主因子なので、全体に戻しても有理同値で零となる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace Kap15.H4Coordinates.Cuts
open H4.Generic.Cycles H4.Generic.Cycles.Product
variable {F A B : Type} [Field F] [CommRing A] [CommRing B]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem factorial_one [IsDomain B] [IsNoetherianRing B] [UniqueFactorizationMonoid B]
    (y : Spec (.of B)) (hy : Order.coheight y = 1) : prime 0 y = 0 := by
  let T := Spec (.of B)
  have : UniqueFactorizationMonoid Γ(T,⊤) :=
    (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.symm.toMulEquiv.uniqueFactorizationMonoid
      (inferInstance : UniqueFactorizationMonoid B)
  have : Nonempty (⊤ : T.Opens) := ⟨⟨y,trivial⟩⟩
  obtain ⟨D,hD,_,h₁,h₀⟩ := Low.prime_on_factorial_open (isAffineOpen_top T) ⟨y,trivial⟩ hy
  have e : D = Finsupp.single y 1 := by
    ext z
    by_cases h : z = y
    · subst z; simpa using h₁
    · rw [Finsupp.single_eq_of_ne h]; exact h₀ z trivial h
  rw [prime,← e,cl_principal 0 hD]

variable [IsDomain A] [IsNoetherianRing A]

theorem prime_zero_of_factorial_quotient (u : A) (hu : u ≠ 0)
    [IsDomain (A ⧸ Ideal.span {u})] [UniqueFactorizationMonoid (A ⧸ Ideal.span {u})]
    (y : Spec (.of A)) (hy : Order.coheight y = 2) (hm : u ∈ y.asIdeal) :
    prime 0 y = 0 := by
  let I : Ideal A := Ideal.span {u}
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have ran (x : Spec (.of A)) : x ∈ Set.range j ↔ I ≤ x.asIdeal := by
    change x ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) ↔ _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    rfl
  have hI : I ≤ y.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  have hn : genericPoint (Spec (.of A)) ∉ Set.range j := by
    rw [ran,genericPoint_eq_bot_of_affine]
    exact fun h => hu (h (Ideal.mem_span_singleton_self u))
  have hnu : ¬ IsUnit u := fun h => y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm h)
  have hp : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  let d : Spec (.of A) := (⟨I,hp⟩ : PrimeSpectrum A)
  have hd : Order.coheight d = 1 :=
    (idealHeight_eq_coheight (.of A) d).symm.trans
      (Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hu) hnu)
  obtain ⟨x,rfl⟩ := (ran y).mpr hI
  have hx := one_in_divisor j hn ((ran d).mpr le_rfl) hd x hy
  have eq : closedPush j 0 (prime 0 x) = prime 0 (j x) := closedPush_single _ _ _ _
  rw [← eq,factorial_one x hx,map_zero]

theorem affineZero_localization {r : ℤ} (k : Type) [Field k] [Algebra k A] [Algebra.FiniteType k A]
    (S : Submonoid A) [Algebra A B] [IsLocalization S B]
    (boundary : ∀ y : Spec (.of A), Order.coheight y = 2 →
      ∀ u ∈ S, u ∈ y.asIdeal → prime 0 y = 0)
    (h : AffineTwoZeroAt r (Spec (.of B))) : AffineTwoZeroAt r (Spec (.of A)) := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have : IsPreimmersion j := IsPreimmersion.of_isLocalization S
  have : Flat j := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S))
  let v := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : LocallyOfFiniteType v := by
    unfold v
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap.mpr inferInstance)
  intro y hy
  refine Low.prime_mem_of_open j (Low.graded_of_finiteType v)
    (⊥ : AddSubgroup (CH (Spec (.of A)) r)) ?_ h y hy
  intro z hz he
  change z ∉ Set.range (PrimeSpectrum.comap (algebraMap A B)) at he
  rw [PrimeSpectrum.localization_comap_range B S] at he
  change ¬ Disjoint (S : Set A) (z.asIdeal : Set A) at he
  obtain ⟨u,hu,hm⟩ := Set.not_disjoint_iff.mp he
  change reduce r (prime 0 z) = 0
  rw [boundary z hz u hu hm,map_zero]

#print axioms affineZero_localization
#print axioms prime_zero_of_factorial_quotient
end Kap15.H4Coordinates.Cuts
end
