import QuadReflection
import FractionPair
import RationalPlace
import NondegenerateLift
import ChartPoint

/-! A quadric with an isotropic point over E specializes to E. The
generic point maps into a purely transcendental extension of E by
reflection; one test point certifies injectivity on the free coordinates. -/

namespace Kap15.Place
open Hilbert Subform MvPolynomial
variable {F E T σ : Type} [Field F] [Field E] [Field T] [Algebra F E] [Algebra E T]
  {m : ℕ} {b : Fin (m+3) → F}

theorem independent_down [Algebra F T] (ht : ∀ c : F, algebraMap F T c =
    algebraMap E T (algebraMap F E c)) {z : σ → T}
    (hz : Function.Injective (aeval (R := E) z)) :
    Function.Injective (aeval (R := F) z) := by
  have h (f : MvPolynomial σ F) :
      aeval (R := E) z (MvPolynomial.map (algebraMap F E) f) = aeval (R := F) z f := by
    have he : (algebraMap E T).comp (algebraMap F E) = algebraMap F T :=
      RingHom.ext fun c => (ht c).symm
    change eval₂Hom (algebraMap E T) z _ = eval₂Hom (algebraMap F T) z f
    rw [eval₂Hom_map_hom,he]
  intro p q he
  apply MvPolynomial.map_injective (algebraMap F E) (algebraMap F E).injective
  apply hz
  rw [h,h,he]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 2600 in
theorem quad_place_ne [NeZero (2 : E)] [Infinite E]
    (hb0 : ∀ i, b i ≠ 0) [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand b + 0*r)]
    (hi : ¬Aniso (fun i => algebraMap F E (b i))) :
    Specializes F (Chart b) E := by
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
  exact Specializes.rational (J := Fin (m+3)) (fun _ => rfl) e

theorem quad_place [NeZero (2 : E)] [Infinite E]
    (hb : Aniso b) [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand b + 0*r)]
    (hi : ¬Aniso (fun i => algebraMap F E (b i))) :
    Specializes F (Chart b) E :=
  quad_place_ne (m := m) (anisotropic_coeff_ne_zero b hb) hi

end Kap15.Place
