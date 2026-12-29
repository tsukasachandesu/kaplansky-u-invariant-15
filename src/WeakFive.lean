import GrowthFive
import WeakFlags

/-! Two extra orders of weak integrality over either version of the flag. -/
namespace Kap15.Hilbert
open Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise
variable {F : Type} [Field F] [CharZero F] {a : Fin 15 → F} {c : Fin 13 → F} {k : ℕ}

theorem SplitsOne_weak_ten (h : SplitsOne (n := 12) a c) (_hc : ∀ i, c i ≠ 0)
    (hG : GrowthParity k c) (hk : k ≤ 10) : WeakParity (k+1) a := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  intro T _ _ z hne hz U hu hd
  by_cases h0 : U = ⊥
  · subst U
    have he : sectionDim (space F z) (⊥ : Submodule F T) = 0 := by
      funext i
      unfold sectionDim dim
      rw [Submodule.mul_bot,finrank_bot]
      rfl
    rw [he]
    exact Eventually.of_forall fun i => by
      change (2 : ℤ) ^ (k+1) ∣ tau (k+1) 0
      rw [map_zero]
      exact dvd_zero _
  have hv : space F z ≠ ⊥ := by
    intro he
    apply hne
    funext i
    have hi := space_mem (F := F) z i
    rw [he] at hi
    exact hi
  obtain ⟨w,u,v,hq,hs⟩ := Cone.split_coordinates h z hz
  have hg := growth_of_section (space_fg z) hu h0 hd
  obtain ⟨r,x,y,N,hx0,hx,hy,hr,he,hrd⟩ :=
    Cone.vertex c (space_fg z) hv (hg.mono (by omega)) hq hs
  exact Cone.weak_of_slice hG (space_fg z) hu hx0 hx hy hr he hrd hd


end Kap15.Hilbert

namespace Kap15.Hilbert
variable {F E : Type} [Field F] [Field E] [CharZero F]
    {a : Fin 15 → F} {p : F →+* E}

theorem one_plane_five (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (hs : ¬ Aniso a) (path : ChartPath F E p [14]) :
    WeakParity 5 (fun i => p (a i)) := by
  obtain ⟨c,hc,hd,he⟩ := residual_thirteen ha hi hs
  let : Algebra F E := p.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  apply SplitsOne_weak_ten (he.map p) (fun i => (map_ne_zero p).mpr (hc i)) (k := 4) _ (by decide)
  cases path with
  | cons b hb rest =>
    cases rest
    exact Thirteen.growth_four hc hb hd

theorem fourteen_parameter_five (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a))
    (path : ChartPath F E p [14]) :
    WeakParity 5 (fun i => algebraMap E (RatFunc E) (p (a i))) := by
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
  exact one_plane_five (fun i => (map_ne_zero r).mpr (ha i)) hb hq hs

theorem weak_flag_five_parameter (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    (path : ChartPath F E p [16,14]) :
    WeakParity 5 (fun i => algebraMap E (RatFunc E) (p (a i))) := by
  obtain ⟨K,_,r,s,hr,hs,rfl⟩ := ChartPath.split (ds := [16]) (es := [14]) path
  let : Algebra F K := r.toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  exact fourteen_parameter_five (a := fun i => r (a i)) (p := s)
    (fun i => (map_ne_zero r).mpr (ha i)) (hr.bound (n := 7) a ha (hi.bound ha)) hs

theorem weak_flag_five (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    (path : ChartPath F E p [16,14]) :
    WeakParity 5 (fun i => p (a i)) :=
  WeakParity.of_map (algebraMap E (RatFunc E)) (weak_flag_five_parameter ha hi path)

theorem weak_flag_five_rat [Algebra F E] (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    (path : ChartPath F E (algebraMap F E) [16,14]) :
    WeakParity 5 (fun i => algebraMap F (RatFunc E) (a i)) := by
  simp only [IsScalarTower.algebraMap_apply F E (RatFunc E)]
  exact weak_flag_five_parameter ha hi path

#print axioms weak_flag_five
#print axioms weak_flag_five_rat
end Kap15.Hilbert
