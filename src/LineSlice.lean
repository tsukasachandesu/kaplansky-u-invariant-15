import WeightPath

/-!
# A linear section with prescribed degree and nonvanishing

Treat a translated ray as a polynomial over the affine parameter ring.
A Bézout identity over its fraction field clears to a nonzero constant
in the parameter ring. A specialization avoiding this constant and the
leading coefficient preserves every pivot needed for a reduced plane.
-/

namespace Kap15.Translate
open Polynomial

theorem constant_bezout {R : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    {p z : R[X]} (hp : Prime p) (hd : p.natDegree ≠ 0) (hz : ¬p ∣ z) :
    ∃ (r : R) (u v : R[X]), r ≠ 0 ∧ u*p + v*z = C r := by
  let K := FractionRing R
  let f := algebraMap R K
  have prim := hp.irreducible.isPrimitive hd
  have irr : Irreducible (p.map f) :=
    (prim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hp.irreducible
  obtain ⟨a,b,h⟩ := irr.coprime_iff_not_dvd.mpr
    (show ¬p.map f ∣ z.map f from fun he => hz ((prim.dvd_iff_fraction_map_dvd_fraction_map K).mpr he))
  have clear (w : K[X]) : ∃ (r : R) (u : R[X]), r ≠ 0 ∧ u.map f = C (f r) * w := by
    obtain ⟨r,hr,hw⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) w
    refine ⟨r,IsLocalization.integerNormalization (nonZeroDivisors R) w,nonZeroDivisors.ne_zero hr,?_⟩
    rw [← smul_eq_C_mul, show f = algebraMap R K from rfl, IsScalarTower.algebraMap_smul]
    exact hw
  obtain ⟨r,u,hr,hu⟩ := clear a
  obtain ⟨s,v,hs,hv⟩ := clear b
  refine ⟨r*s,C s*u,C r*v,mul_ne_zero hr hs,?_⟩
  apply Polynomial.map_injective f (IsFractionRing.injective R K)
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_mul,map_C,map_C,map_C,hu,hv,map_mul,map_mul]
  linear_combination C (f r) * C (f s) * h

variable {σ F : Type} [Field F] [Infinite F]

theorem specialize_avoiding {p z : (MvPolynomial σ F)[X]} (hp : Prime p)
    (hd : p.natDegree ≠ 0) (hz : ¬p ∣ z) :
    ∃ b : σ → F, (p.map (MvPolynomial.eval b)).natDegree = p.natDegree ∧
      ∀ q : F[X], Irreducible q → q ∣ p.map (MvPolynomial.eval b) →
        ¬ q ∣ z.map (MvPolynomial.eval b) := by
  classical
  obtain ⟨r,u,v,hr,h⟩ := constant_bezout hp hd hz
  have hn : r * p.leadingCoeff ≠ 0 := mul_ne_zero hr (leadingCoeff_ne_zero.mpr hp.ne_zero)
  have ex : ∃ b : σ → F, MvPolynomial.eval b (r * p.leadingCoeff) ≠ 0 := by
    by_contra! bad
    exact hn (MvPolynomial.funext fun b => (bad b).trans (map_zero _).symm)
  obtain ⟨b,hb⟩ := ex
  rw [map_mul] at hb
  have h₁ := left_ne_zero_of_mul hb
  have h₂ := right_ne_zero_of_mul hb
  refine ⟨b,natDegree_map_of_leadingCoeff_ne_zero _ h₂,?_⟩
  intro q hq hqp hqz
  have e := congrArg (Polynomial.map (MvPolynomial.eval b)) h
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C] at e
  have hdv : q ∣ C (MvPolynomial.eval b r) := by
    rw [← e]
    exact dvd_add (dvd_mul_of_dvd_right hqp _) (dvd_mul_of_dvd_right hqz _)
  exact hq.not_isUnit (isUnit_of_dvd_unit hdv (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h₁)))

theorem factor_bad_mod_four {p : F[X]} (hd : ¬4 ∣ p.natDegree) :
    ∃ q : F[X], Irreducible q ∧ q ∣ p ∧ ¬4 ∣ q.natDegree := by
  by_contra! h
  apply hd
  have hn : ∀ z : F[X], z ∣ p → 4 ∣ z.natDegree := by
    intro z
    induction z using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
    | mul u i hu hi ih =>
      intro hz
      rw [natDegree_mul hi.ne_zero hu]
      exact dvd_add (h i hi (dvd_of_mul_right_dvd hz)) (ih (dvd_of_mul_left_dvd hz))
  exact hn p dvd_rfl

end Kap15.Translate
