import H4OpenAISurface
import H4TowerNull

/-! # 素点での局所長とイデアル商の加法性

The local length, transport and exactness lemmas are adapted from
OpenAI/math (Apache-2.0), https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/CycleClass/Thom/LocalizedModuleLength.lean
The quotient identification uses H4OpenAISurface's existing port.
-/
noncomputable section
namespace H4.Tower.CodimTwo
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

universe u v
variable (R : Type u) [CommRing R]

def localLength (M : Type v) [AddCommGroup M] [Module R M] (p : PrimeSpectrum R) : ℕ∞ :=
  Module.length (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M)

variable {R} {M N L : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

theorem localLength_equiv (e : M ≃ₗ[R] N) (p : PrimeSpectrum R) :
    localLength R M p = localLength R N p :=
  (LinearEquiv.ofBijective (LocalizedModule.map p.asIdeal.primeCompl e.toLinearMap)
    ⟨LocalizedModule.map_injective _ _ e.injective,
      LocalizedModule.map_surjective _ _ e.surjective⟩).length_eq

theorem localLength_additivity (f : M →ₗ[R] N) (g : N →ₗ[R] L)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (p : PrimeSpectrum R) :
    localLength R N p = localLength R M p + localLength R L p :=
  Module.length_eq_add_of_exact (LocalizedModule.map p.asIdeal.primeCompl f)
    (LocalizedModule.map p.asIdeal.primeCompl g)
    (LocalizedModule.map_injective _ _ hf) (LocalizedModule.map_surjective _ _ hg)
    (LocalizedModule.map_exact _ f g hfg)

open OAI.AlgebraicGeometry.Divisors.LineBundles.LocalizedEquationLength.BundleCycles

def mult (I : Ideal R) (p : PrimeSpectrum R) : ℕ∞ := localLength R (R ⧸ I) p

theorem mult_at (I : Ideal R) (p : PrimeSpectrum R) :
    mult I p = Order.coheight (I.map (algebraMap R (Localization.AtPrime p.asIdeal))) :=
  (localizedIdealQuotientEquiv p.asIdeal.primeCompl I).length_eq.trans Module.length_quotient

theorem mult_colon (Q : Ideal R) (a : R) (p : PrimeSpectrum R) :
    mult Q p = mult (Q.colon {a}) p + mult (Q ⊔ Ideal.span {a}) p := by
  let f := LinearMap.toSpanSingleton R (R ⧸ Q) (Q.mkQ a)
  have ker : f.ker = Q.colon {a} := by
    ext r
    rw [LinearMap.mem_ker, Submodule.mem_colon_singleton]
    change r • Q.mkQ a = 0 ↔ _
    rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have ran : f.range = Submodule.map Q.mkQ (Ideal.span {a}) := by
    ext x
    change (∃ r, r • Q.mkQ a = x) ↔ _
    rw [show Ideal.span {a} = Submodule.span R ({a} : Set R) from rfl,
      Submodule.map_span,Set.image_singleton,Submodule.mem_span_singleton]
  have e := localLength_additivity f.range.subtype f.range.mkQ f.range.subtype_injective
    f.range.mkQ_surjective (LinearMap.exact_subtype_mkQ f.range) p
  rw [← localLength_equiv f.quotKerEquivRange p,ker,ran,
    localLength_equiv (Submodule.quotientQuotientEquivQuotientSup Q (Ideal.span {a})) p] at e
  exact e

#check mult_colon
#print axioms localLength_additivity
#print axioms mult_at
#print axioms mult_colon
end H4.Tower.CodimTwo
end
