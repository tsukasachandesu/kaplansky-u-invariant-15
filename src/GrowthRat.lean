import TopCut
import QuadPlace

/-!
# Purely transcendental extension and specialization on an isotropic quadric
-/

namespace Kap15.Hilbert
open Module Filter Submodule Graded
open scoped Pointwise
variable {F : Type} [Field F] [CharZero F]
    {k n : ℕ} {a : Fin n → F}

theorem GrowthParity.rational (h : GrowthParity k a) (J : Type) [Fintype J] :
    GrowthParity k (fun i => algebraMap F (FractionRing (MvPolynomial J F)) (a i)) := by
  let R := MvPolynomial J F
  let K := FractionRing R
  let C := pieces F (Finset.univ : Finset J)
  let f := IsScalarTower.toAlgHom F R K
  let X := C.map f.toLinearMap
  have hi : Function.Injective f := IsFractionRing.injective R K
  have hfg : X.FG := (pieces_fg _).map _
  have h1 : 1 ≤ X := Submodule.one_le.mpr
    ⟨1,Submodule.one_le.mp (pieces_one _),map_one f⟩
  have hg : Generates X := by
    have hg : Monotone fun n : ℕ => C^n := power_grows (pieces_one _)
    intro x
    obtain ⟨p,q,hq,hpq⟩ := IsFractionRing.div_surjective R x
    obtain ⟨i,hp⟩ := polynomial_cover p
    obtain ⟨j,hq'⟩ := polynomial_cover q
    have hn : f q ≠ 0 := (map_ne_zero_iff f hi).mpr (nonZeroDivisors.ne_zero hq)
    refine ⟨i+j,f p,f q,?_,?_,hn,((div_eq_iff hn).mp hpq).symm⟩
    · unfold X
      rw [← Submodule.map_pow]
      exact ⟨p,hg (by omega : i ≤ i+j) hp,rfl⟩
    · unfold X
      rw [← Submodule.map_pow]
      exact ⟨q,hg (by omega : j ≤ i+j) hq',rfl⟩
  have hc := pieces_lead F (Finset.univ : Finset J)
  exact h.degree_one hfg h1 hg (hc.congr fun i => (dim_pow_map f hi i).symm)

end Kap15.Hilbert

namespace Kap15.Place
open Hilbert Subform MvPolynomial
variable {F E : Type} [Field F] [Field E] [Algebra F E]
    {m : ℕ} {b : Fin (m+3) → F}

-- The reflection and coordinate embedding are shared with quad_place_ne.
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 2600 in
theorem quad_parity [CharZero E] {n k : ℕ} {c : Fin n → F}
    (hb0 : ∀ i, b i ≠ 0) [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand b + 0*r)]
    (hi : ¬Aniso (fun i => algebraMap F E (b i))) :
    GrowthParity k (fun i => algebraMap F E (c i)) →
    GrowthParity k (fun i => algebraMap F (Chart b) (c i)) := by
  intro h
  classical
  let a := fun i => algebraMap F E (b i)
  have ha (i) : a i ≠ 0 := (map_ne_zero _).mpr (hb0 i)
  let j := Fin.last (m+2)
  obtain ⟨v,hv,hq⟩ := center_exists a ha (NeZero.ne _) hi j
  have := chart_field (m := m) a ha
  let T := Chart (m := m) a
  let : NeZero (2 : T) := NeZero.nat_of_injective (n := 2) (algebraMap E T).injective
  let : Algebra F T := ((algebraMap E T).comp (algebraMap F E)).toAlgebra
  let p := standard (m := m) a
  have hp : Function.Injective (aeval (R := F) (front p)) := by
    apply independent_down (F := F) (E := E) (T := T) (z := front p) (fun _ => rfl)
    unfold p
    rw [eval_standard]
    exact inc_inj
  obtain ⟨P,g,hP,hj,hg⟩ := reflected_point (a := a) (p := p) hq j hv (ha j)
    (standard_last (m := m) a) (standard_quad (m := m) ha)
  let A := MvPolynomial (Fin (m+3)) E
  let K := FractionRing A
  let : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  let f := algebraMap A K
  have hf : Function.Injective f := IsFractionRing.injective A K
  have hn : f (P j) ≠ 0 := by
    intro h
    exact hj (by rw [(map_eq_zero_iff f hf).mp h,map_zero])
  have hc (c : F) : algebraMap F K c = f (C (algebraMap F E c)) := rfl
  let z := fun i => f (P i) / f (P j)
  have hz : ∑ i, algebraMap F K (b i) * z i ^ 2 = 0 := by
    have e := congrArg f hP
    simp only [Q,map_sum,map_mul,map_pow,map_zero] at e
    simp only [z,div_pow,← mul_div_assoc,← Finset.sum_div]
    change (∑ i, f (C (a i)) * f (P i) ^ 2) / _ = 0
    rw [e,zero_div]
  have hz' : z j = 1 := div_self hn
  have ht (c : F) : ∃ t : A, algebraMap F K c = f t ∧ algebraMap F T c = g t :=
    ⟨C (algebraMap F E c),hc c,(g.commutes (algebraMap F E c)).symm⟩
  have hx := fraction_independent f hf g.toRingHom ht
    (fun i : Fin (m+1) => P i.castSucc.castSucc) hj hp
    (fun i => hg i.castSucc.castSucc)
  obtain ⟨e,_,_⟩ := lift_nondegenerate (m := m) hb0 z hz' hz hx
  apply GrowthParity.of_map e.toRingHom
  have hh := h.rational (Fin (m+3))
  have he (i) : e.toRingHom (algebraMap F (Chart b) (c i)) =
      algebraMap E K (algebraMap F E (c i)) := e.commutes (c i)
  simp only [he]
  exact hh


end Kap15.Place
#print axioms Kap15.Hilbert.GrowthParity.rational
#print axioms Kap15.Place.quad_parity
