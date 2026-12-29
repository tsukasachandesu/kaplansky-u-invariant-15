import HyperbolicParity
import ParityDescent
import ExtraParameter
import GrowthSmall
import PlaneBound

/-! Integrality over the two-step 16,14 flag and over its rational
parameter. The extra parameter comes from the auxiliary 15-form. -/
namespace Kap15.Hilbert
variable {F E : Type} [Field F] [Field E] [CharZero F]
    {a : Fin 15 → F} {p : F →+* E}

theorem weak_one_plane (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (hs : ¬ Aniso a) (path : ChartPath F E p [14]) :
    WeakParity 3 (fun i => p (a i)) := by
  obtain ⟨c,hc,hd,he⟩ := residual_thirteen ha hi hs
  let : Algebra F E := p.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  apply SplitsOne_weak (he.map p) (fun i => (map_ne_zero p).mpr (hc i)) (k := 2) _ (by decide)
  cases path with
  | cons b hb rest =>
    cases rest
    exact Thirteen.growth_two hc hb hd

theorem weak_fourteen_parameter (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (path : ChartPath F E p [14]) :
    WeakParity 3 (fun i => algebraMap E (RatFunc E) (p (a i))) := by
  have := chart_field (m := 12) a ha
  let K := Chart (m := 12) a
  let r := algebraMap F K
  have : CharZero K := charZero_of_injective_algebraMap r.injective
  have hb : IndexBound K 6 (EvenAlg (fun i => r (a i))) :=
    odd_bound_step (m := 12) (n := 7) a ha hi a ha le_rfl (Or.inr le_rfl)
  have hq : ¬Aniso (fun i => r (a i)) := by
    obtain ⟨x,hx,h⟩ := quadric_isotropic_point_gen 12 a ha
    exact fun e => hx (e x h)
  obtain ⟨T,_,j,s,hs,hsq⟩ := path.base_change r
  obtain ⟨u,hu⟩ := parameter_of_charts (a := a) path j s hsq
  apply WeakParity.of_map u
  simp only [hu,hsq]
  exact weak_one_plane (fun i => (map_ne_zero r).mpr (ha i)) hb hq hs

theorem weak_flag_parameter (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    (path : ChartPath F E p [16,14]) :
    WeakParity 3 (fun i => algebraMap E (RatFunc E) (p (a i))) := by
  obtain ⟨K,_,r,s,hr,hs,rfl⟩ := ChartPath.split (ds := [16]) (es := [14]) path
  let : Algebra F K := r.toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  exact weak_fourteen_parameter (a := fun i => r (a i)) (p := s)
    (fun i => (map_ne_zero r).mpr (ha i)) (hr.bound (n := 7) a ha (hi.bound ha)) hs

theorem weak_flag (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    (path : ChartPath F E p [16,14]) :
    WeakParity 3 (fun i => p (a i)) :=
  WeakParity.of_map (algebraMap E (RatFunc E)) (weak_flag_parameter ha hi path)

theorem weak_flag_rat [Algebra F E] (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    (path : ChartPath F E (algebraMap F E) [16,14]) :
    WeakParity 3 (fun i => algebraMap F (RatFunc E) (a i)) := by
  simp only [IsScalarTower.algebraMap_apply F E (RatFunc E)]
  exact weak_flag_parameter ha hi path

#print axioms weak_flag
#print axioms weak_flag_rat
end Kap15.Hilbert
