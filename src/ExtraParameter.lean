import ChartBase

/-! The auxiliary quadric has one more transcendental parameter than
the last quadric of the flag. The same field therefore contains a
rational function field over the latter. -/
namespace Kap15
open Polynomial
open scoped nonZeroDivisors
variable {K E T : Type} [Field K] [Field E] [Field T]

theorem chart_trdeg {m : ℕ} (b : Fin (m+3) → K)
    [Fact (∀ r : ChartFrac K m, r^2 ≠ radicand (m := m) b + 0*r)] :
    Algebra.trdeg K (Chart b) = ↑(m+1 : ℕ) := by
  have h1 : Algebra.trdeg (ChartPoly K m) (ChartFrac K m) = 0 :=
    trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (ChartFrac K m) (ChartPoly K m)⁰)
  have h2 : Algebra.trdeg (ChartFrac K m) (Chart b) = 0 := trdeg_eq_zero
  rw [←trdeg_add_eq K (ChartFrac K m),h2,add_zero,
    ←trdeg_add_eq K (ChartPoly K m),h1,add_zero]
  simp [ChartPoly,MvPolynomial.trdeg_of_isDomain]

theorem embed_parameter [Algebra K E] [Algebra K T]
    (j : E →+* T) (hj : ∀ x, j (algebraMap K E x) = algebraMap K T x)
    (hlt : Algebra.trdeg K E < Algebra.trdeg K T) :
    ∃ u : RatFunc E →+* T, ∀ x, u (algebraMap E (RatFunc E) x) = j x := by
  let : Algebra E T := j.toAlgebra
  have : IsScalarTower K E T := IsScalarTower.of_algebraMap_eq fun c => (hj c).symm
  have ht : Algebra.trdeg E T ≠ 0 := by
    intro h0
    rw [← trdeg_add_eq K E (A := T),h0,add_zero] at hlt
    exact lt_irrefl _ hlt
  have : Algebra.Transcendental E T := trdeg_ne_zero_iff.mp ht
  obtain ⟨z,hz⟩ := Algebra.Transcendental.transcendental (R := E) (A := T)
  let f := aeval (R := E) z
  have hf : Function.Injective f := transcendental_iff_injective.mp hz
  let g : RatFunc E →ₐ[E] T := RatFunc.liftAlgHom f
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hf)
  exact ⟨g.toRingHom,fun x => g.commutes x⟩

theorem parameter_of_charts {a : Fin 15 → K}
    [Fact (∀ r : ChartFrac K 12, r^2 ≠ radicand (m := 12) a + 0*r)]
    {p : K →+* E} (h : ChartPath K E p [14])
    (j : E →+* T) (i : Chart (m := 12) a →+* T)
    (hs : ∀ c, j (p c) = i (algebraMap K (Chart (m := 12) a) c)) :
    ∃ u : RatFunc E →+* T, ∀ x, u (algebraMap E (RatFunc E) x) = j x := by
  cases h with
  | cons b hb rest =>
    cases rest
    let : Algebra K T := (i.comp (algebraMap K (Chart (m := 12) a))).toAlgebra
    let f : Chart (m := 12) a →ₐ[K] T := { i with commutes' := fun _ => rfl }
    apply embed_parameter (K := K) j hs
    refine lt_of_lt_of_le ?_ (trdeg_le_of_injective f f.injective)
    rw [chart_trdeg (m := 11) b,chart_trdeg (m := 12) a]
    exact_mod_cast (by decide : 11+1 < 12+1)

end Kap15
