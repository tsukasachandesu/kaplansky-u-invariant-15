import GrowthRat
import LineRulesProof

/-!
# One step over a sixteen-variable chart

This form of the descent uses only IndexBound and allows the form
defining the chart to become isotropic after a change of ground field.
-/
namespace Kap15.Hilbert
open Module Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F E : Type} [Field F] [CharZero F] [Field E] {p : F →+* E}
    {k : ℕ} {a : Fin 15 → F} {b : Fin 16 → F}

-- The weak flag comparison in WeakFive uses the index only through this bound.
theorem weak_bound_five_parameter (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (path : ChartPath F E p [16,14]) :
    WeakParity 5 (fun i => algebraMap E (RatFunc E) (p (a i))) := by
  obtain ⟨K,_,r,s,hr,hs,rfl⟩ := ChartPath.split (ds := [16]) (es := [14]) path
  let : Algebra F K := r.toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  exact fourteen_parameter_five (a := fun i => r (a i)) (p := s)
    (fun i => (map_ne_zero r).mpr (ha i)) (hr.bound (n := 7) a ha hi) hs

theorem weak_bound_five_rat [Algebra F E] (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (path : ChartPath F E (algebraMap F E) [16,14]) :
    WeakParity 5 (fun i => algebraMap F (RatFunc E) (a i)) := by
  simp only [IsScalarTower.algebraMap_apply F E (RatFunc E)]
  exact weak_bound_five_parameter ha hi path


variable [Fact (∀ r : Rat14 F, r^2 ≠ rad b + 0*r)]

-- FlagDescent with the comparison supplied and the weaker index hypothesis.
set_option maxHeartbeats 2200000 in
theorem flag_descent_bound (hk : k+1 ≤ 5)
    (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a)) (hb : Aniso b)
    (hf : GrowthParity (k+1) a) : GrowthParity k (fun i => algebraMap F (Quad b) (a i)) := by
  obtain ⟨L,iL,kL,fL,tower,path,x,y,σ,φ,hxy,hσx,hσy,hφ,_⟩ := Line.generic_flag hb
  have hb' := anisotropic_coeff_ne_zero b hb
  have : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) :=
    inferInstanceAs (Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t))
  have hp : ChartPath F L (algebraMap F L) [16,14] := by
    rw [IsScalarTower.algebraMap_eq F (Quad b) L]
    exact ChartPath.cons (m := 13) b hb' path
  have he := (weak_bound_five_rat ha hi hp).lower hk
  have hc := lineRules F b hb _ x y σ φ hxy hσx hσy hφ
  exact step_hom (K := Quad b) φ (X := space F (standard (m := 13) b))
    (D' := span (RatFunc L) {1,(RatFunc.X : RatFunc (RatFunc L))}) (d := 13) hc hf he (space_fg _) (space_one (standard_last (m := 13) b))
    (standard_generates (m := 13) (a := b)) (standard_lead (m := 13) hb')
    (fg_span ((Set.finite_singleton _).insert _))


theorem GrowthParity.chart_step (hf : GrowthParity (k+1) a) (hk : k+1 ≤ 5)
    (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a)) (hb : ∀ i, b i ≠ 0) :
    GrowthParity k (fun i => algebraMap F (Quad b) (a i)) := by
  by_cases h : Aniso b
  · exact flag_descent_bound hk ha hi h hf
  have : Fact (∀ t : ChartFrac F 13, t^2 ≠ radicand (m := 13) b + 0*t) :=
    inferInstanceAs (Fact (∀ t : Rat14 F, t^2 ≠ rad b + 0*t))
  exact Place.quad_parity (E := F) (m := 13) (c := a) hb h (hf.lower (by omega))

end Kap15.Hilbert
#print axioms Kap15.Hilbert.GrowthParity.chart_step
