import OneWitt
import PolynomialStep

/-! The one-plane restriction with a free parameter and odd base change. -/
namespace Kap15
variable {F E L : Type} [Field F] [Field E] [Field L]
variable {a : Fin 15 → F} {p : F →+* E}

theorem Aniso.rational {n : ℕ} {c : Fin n → E} (h : Aniso c) :
    Aniso (fun i => algebraMap E (RatFunc E) (c i)) := by
  have ht := anisotropic_fractionRing (F := RatFunc E)
    (fun i => Polynomial.C (c i)) (anisotropic_polynomial c h)
  simp only [RatFunc.algebraMap_C] at ht
  exact ht

theorem one_witt_rat_odd [CharZero F] (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (hs : ¬ Aniso a) (path : ChartPath F E p [14])
    [Algebra (RatFunc E) L] [FiniteDimensional (RatFunc E) L]
    (ho : Odd (Module.finrank (RatFunc E) L)) :
    NoPlane (fun i => algebraMap (RatFunc E) L (algebraMap E (RatFunc E) (p (a i)))) := by
  have := path.neTwo
  obtain ⟨c,hc,h⟩ := one_witt_residual ha hi hs path
  exact (h.map ((algebraMap (RatFunc E) L).comp (algebraMap E (RatFunc E)))).no_plane
    (Curve.Springer.anisotropic_of_odd_finrank _ hc.rational ho)

#print axioms one_witt_rat_odd
end Kap15
