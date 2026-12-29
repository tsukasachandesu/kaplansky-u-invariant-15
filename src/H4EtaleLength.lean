import H4OpenAISurface
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# 有限分離拡大後の被約な局所環での枝ごとの長さ

OpenAI の素因子フィルトレーションに第二の方程式 0 を入れる。
零因子を持つ局所環でも極小素点での長さは 1 であり、
閉点の因子は Euler 長に寄与しない。
-/
noncomputable section
open IsLocalRing
open OAI.AlgebraicGeometry.Divisors.LineBundles
open PrimeFiltration.BundleCycles MultiplicationSequence.BundleCycles
open SurfaceIntersectionFormula.BundleCycles SurfaceFiltrationExpansion.BundleCycles
open PrimeIntersectionLength.BundleCycles LocalizedEquationLength.BundleCycles
open LocalIntersectionLength.BundleCycles TwoEquationEulerFunctorial.BundleCycles
namespace H4.Etale
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {R : Type} [CommRing R]

theorem multiplicity [IsReduced R] {P : Ideal R}
    (hp : P ∈ (Ideal.span {(0:R)}).minimalPrimes) :
    primeEquationMultiplicity 0 P hp.isPrime = 1 := by
  have : P.IsPrime := hp.isPrime
  let S := Localization.AtPrime P
  have h : P ∈ (⊥ : Ideal R).minimalPrimes := by simpa using hp
  have z := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes S P ⊥ h
  rw [Ideal.map_bot,IsLocalization.AtPrime.map_eq_maximalIdeal] at z
  have zero : (⊥ : Ideal S) = maximalIdeal S := (nilradical_eq_zero S).symm.trans z
  have : IsSimpleModule S (S ⧸ maximalIdeal S) :=
    isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal S,inferInstance,⟨LinearEquiv.refl _ _⟩⟩
  change (Module.length S (S ⧸ Ideal.span {algebraMap R S 0})).toNat = 1
  rw [map_zero,Ideal.span_singleton_zero,zero,Module.length_eq_one]
  rfl

theorem value_zero [IsNoetherianRing R] (a : R) (ha : a ∈ nonZeroDivisors R)
    (hI : IsFiniteLength R (R ⧸ Ideal.span {a,0})) :
    localIntersectionLength a 0 hI = ((Order.coheight (Ideal.span {a})).toNat : ℤ) := by
  have e : equationCokernel (0:R) R ≃ₗ[R] R := by
    unfold equationCokernel equationEndomorphism
    rw [zero_smul,LinearMap.range_zero]
    exact Submodule.quotEquivOfEqBot _ rfl
  have hb : Module.IsTorsionBy R R 0 := fun x => zero_smul R x
  unfold localIntersectionLength
  rw [twoEquationEulerLength_equiv a 0 hI e _ hb]
  have hk : (equationEndomorphism a R).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y he
    exact sub_eq_zero.mp (ha.2 (x-y) (by rw [mul_comm,mul_sub]; exact sub_eq_zero.mpr he))
  have hr : (equationEndomorphism a R).range = Ideal.span {a} := by
    ext x
    rw [LinearMap.mem_range,Ideal.mem_span_singleton]
    exact exists_congr fun y => eq_comm
  unfold EquationFiniteLength.BundleCycles.twoEquationEulerLength
    EquationEulerLength.BundleCycles.equationEulerLength equationKernel equationCokernel
  rw [hk,Module.length_bot,hr,Module.length_quotient,ENat.toNat_zero,Nat.cast_zero,sub_zero]

variable [IsNoetherianRing R] [IsLocalRing R] (a : R)
  (ha : a ∈ nonZeroDivisors R) (hI : IsFiniteLength R (R ⧸ Ideal.span {a,0}))
  (dim : ∀ J : Ideal R, J.IsPrime → J ∉ (⊥ : Ideal R).minimalPrimes → J = maximalIdeal R)

include ha dim in
theorem filter_zero (F : PrimeFiltrationAbove (⊥ : Submodule R (equationCokernel (0:R) R))) :
    F.eulerSum a 0 hI (equationCokernel_annihilated (0:R) R) =
      (F.factors.map (surfacePrimeIntersectionWeight a 0)).sum := by
  generalize (⊥ : Submodule R (equationCokernel (0:R) R)) = N at F
  induction F with
  | top => rfl
  | step N L hNL J hJ e tail ih =>
    have := hJ
    have b := LocalizedPrimeFactor.BundleCycles.annihilator_mem_ideal J 0
      (PrimeFiltrationEuler.BundleCycles.primeFactor_annihilated 0 (equationCokernel_annihilated (0:R) R) N L J e)
    refine congrArg₂ (· + ·) ?_ ih
    by_cases h : J ∈ (Ideal.span {(0:R)}).minimalPrimes
    · rw [surfacePrimeIntersectionWeight,if_pos h]
      exact twoEquationEulerLength_prime a J 0 hI b
        (fun he => notMem_nonZeroDivisors_of_mem_mem_minimalPrimes he (by simpa [minimalPrimes] using h) ha)
    · rw [surfacePrimeIntersectionWeight,if_neg h]
      apply twoEquationEulerLength_zero_of_finite
      apply Module.length_ne_top_iff.mpr
      apply LocalIntersectionFiniteness.BundleCycles.finiteLength_quotient_of_radical_maximal
      exact hJ.radical.trans (dim J hJ (by simpa using h))

include ha dim hI in
theorem branches [IsReduced R] :
    ((Order.coheight (Ideal.span {a})).toNat : ℤ) =
      ∑ P ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {(0:R)})).toFinset,
        ((Order.coheight (P ⊔ Ideal.span {a})).toNat : ℤ) := by
  let F := modulePrimeFiltration (R:=R) (M:=equationCokernel (0:R) R)
  have e : localIntersectionLength a 0 hI = surfaceIntersectionNumber a 0 :=
    (F.whole_eulerSum_eq a 0 hI (equationCokernel_annihilated (0:R) R)).symm.trans
    ((filter_zero a ha hI dim F).trans ((Finset.sum_list_map_count F.factors
      (surfacePrimeIntersectionWeight a 0)).trans (surface_filtration_weighted_sum a 0 F)))
  rw [← value_zero a ha hI,e,surfaceIntersectionNumber]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hp : P ∈ (Ideal.span {(0:R)}).minimalPrimes := (Set.Finite.mem_toFinset _).mp hP
  rw [surfaceIntersectionSummand,dif_pos hp,multiplicity hp,Nat.cast_one,one_mul,
    primeIntersectionQuotientLength,Module.length_quotient]

#print axioms branches
end H4.Etale
end
