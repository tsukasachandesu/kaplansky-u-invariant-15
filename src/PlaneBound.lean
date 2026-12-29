import PlaneOdd
import OneWitt
import ChartBase

/-! A uniform Witt index bound over a fourteen-variable function field. -/

namespace Kap15
variable {F E L : Type} [Field F] [Field E] [Field L]

theorem NoPlane.of_map {n : ℕ} {a : Fin n → F} (f : F →+* E)
    (h : NoPlane (fun i => f (a i))) : NoPlane a := by
  intro x y li hx hy hxy
  apply h _ _ (pair_map li f)
  · simpa only [map_sum,map_mul,map_pow,map_zero,Function.comp_apply] using congrArg f hx
  · simpa only [map_sum,map_mul,map_pow,map_zero,Function.comp_apply] using congrArg f hy
  · simpa only [map_sum,map_mul,map_zero,Function.comp_apply] using congrArg f hxy

theorem NoPlane.odd_extension [NeZero (2 : F)] {n : ℕ} {a : Fin (n+3) → F}
    (h : NoPlane a) (ha : ∀ i, a i ≠ 0)
    [Algebra F E] [FiniteDimensional F E] (ho : Odd (Module.finrank F E)) :
    NoPlane (fun i => algebraMap F E (a i)) := by
  by_cases an : Aniso a
  · intro x y li hx
    exact (li.ne_zero 0 (Curve.Springer.anisotropic_of_odd_finrank a an ho x hx)).elim
  letI : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  unfold Aniso at an
  push Not at an
  obtain ⟨x,hx,hx0⟩ := an
  obtain ⟨c,hc,⟨e⟩⟩ := split_diagonal ha ⟨x,hx0,hx⟩
  have an' : Aniso c := by
    intro v hv
    by_contra hv0
    let u : Fin (n+3) → F := e.symm (v,0,0)
    let w : Fin (n+3) → F := e.symm (0,1,0)
    have li : LinearIndependent F ![u,w] := by
      refine linearIndependent_fin2.mpr ⟨?_,?_⟩
      · intro he
        have hz : ((0 : Fin (n+1) → F),(1:F),(0:F)) = 0 :=
          e.symm.injective (show w = e.symm 0 from he.trans (map_zero _).symm)
        exact one_ne_zero (congrArg (fun p => p.2.1) hz)
      · intro r he
        have hh : r • ((0 : Fin (n+1) → F),(1:F),(0:F)) = (v,0,0) :=
          e.symm.injective ((map_smul e.symm r _).trans he)
        exact hv0 (by simpa using (congrArg Prod.fst hh).symm)
    have h0 : Diag c v = 0 := by
      simpa only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,pow_two] using hv
    have hu : Diag a u = 0 := by
      rw [show u = e.symm (v,0,0) from rfl, e.symm.map_app]
      exact show Diag c v + (0:F)*0 = 0 by rw [h0,zero_mul,add_zero]
    have hw : Diag a w = 0 := by
      rw [show w = e.symm (0,1,0) from rfl, e.symm.map_app]
      exact show Diag c 0 + (1:F)*0 = 0 by simp
    have he : Diag a (u+w) = 0 := by
      unfold u w
      rw [← map_add, e.symm.map_app]
      change Diag c (v+0) + (0+1:F)*(0+0) = 0
      simp [h0]
    simp only [Diag, QuadraticMap.weightedSumSquares_apply,smul_eq_mul,Pi.add_apply] at hu hw he
    apply h u w li (by simpa only [pow_two] using hu) (by simpa only [pow_two] using hw)
    apply (mul_eq_zero.mp (show 2 * ∑ i, a i * u i * w i = 0 from ?_)).resolve_left (NeZero.ne _)
    rw [← show (∑ i, a i * ((u i + w i) * (u i + w i))) - (∑ i, a i * (u i * u i)) -
      (∑ i, a i * (w i * w i)) = 2 * ∑ i, a i * u i * w i from by
        simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring, he,hu,hw, sub_zero,sub_zero]
  exact ((show SplitsOne a c from ⟨e⟩).map (algebraMap F E)).no_plane
    (Curve.Springer.anisotropic_of_odd_finrank c an' ho)

theorem no_plane_fourteen [CharZero F] {a : Fin 15 → F} {p : F →+* E}
    (ha : ∀ i, a i ≠ 0) (hi : IndexBound F 6 (EvenAlg a)) (path : ChartPath F E p [14]) :
    NoPlane (fun i => p (a i)) := by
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
  apply NoPlane.of_map j
  simp only [hsq]
  exact one_witt (fun i => (map_ne_zero _).mpr (ha i)) hb hq hs

theorem no_plane_two_steps [CharZero F] {a : Fin 15 → F} {p : F →+* E}
    (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a) (path : ChartPath F E p [16,14]) :
    NoPlane (fun i => p (a i)) := by
  obtain ⟨K,_,r,s,hr,hs,rfl⟩ := ChartPath.split (ds := [16]) (es := [14]) path
  have : CharZero K := ⟨fun i j he => Nat.cast_injective (R := F) (r.injective
    ((map_natCast r i).trans (he.trans (map_natCast r j).symm)))⟩
  exact no_plane_fourteen (a := fun i => r (a i)) (p := s) (fun i => (map_ne_zero r).mpr (ha i))
    (hr.bound (n := 7) a ha (hi.bound ha)) hs

#print axioms no_plane_two_steps
end Kap15
