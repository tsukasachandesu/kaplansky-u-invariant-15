import CleanMultivariate
import FactorDegree
import CurveSpringer

/-!
# A clean pencil for the matrix step

Every prime divisor of the multiplier supports a nonzero isotropic
vector after reduction. For the primes of odd multiplicity we have two.
Anisotropy over odd extensions then gives a numerical obstruction to
the total degree of the multiplier.
-/

namespace Kap15
open MvPolynomial Subform Translate
variable {F : Type} [Field F] {a : Fin 15 → F} {b : Fin 16 → F}
variable {p : Poly14 F} {U V : Fin 15 → Poly14 F}

theorem clean_pencil [Infinite F] [NeZero (2 : F)] (hb : Aniso b)
    (hV : normPoly a V ≠ 0)
    (he : C (b (Fin.castSucc (Fin.last 14))) * normPoly a U =
      chartPoly b * normPoly a V) (ho : dotPoly a U V = 0) :
    ∃ u v, BinaryRep (fun i => C (a i)) (chartRatio b) u v ∧ Clean (chartRatio b) u v := by
  have h : BinaryRep (fun i => C (a i)) (chartRatio b) U V := by
    refine ⟨hV,?_,ho⟩
    change normPoly a U = chartRatio b * normPoly a V
    rw [chartRatio,chartWeight,mul_assoc,← he,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (anisotropic_coeff_ne_zero b hb _),map_one,one_mul]
  have hk : chartWeight b ≠ 0 := inv_ne_zero (anisotropic_coeff_ne_zero b hb _)
  have hc (i) : chartCoeff b i ≠ 0 := mul_ne_zero hk (anisotropic_coeff_ne_zero b hb _)
  have hl : chartConst b ≠ 0 := mul_ne_zero hk (anisotropic_coeff_ne_zero b hb _)
  rw [chartRatio_gen] at h ⊢
  exact clean_mv (m := 11) hc hl (chart_no_square hb) (chart_no_root hb) h

theorem even_of_vector [Infinite F] [NeZero (2 : F)] (ha : Aniso a) (hp : Prime p)
    (h : p ∣ Q (fun i => C (a i)) V) (i : Fin 15) (hi : ¬ p ∣ V i) :
    2 ∣ p.totalDegree := by
  obtain ⟨f,he⟩ := realize (fun _ : Fin 14 => (1:ℕ)) hp.ne_zero
  rw [weight_total] at he
  rw [←he]
  by_cases hn : (path f p).natDegree = 0
  · rw [hn];exact dvd_zero _
  let K := Rat14 F
  obtain ⟨E,ie,ia,fd,j,hdim,hj,hC⟩ := field_of_prime (path_prime f hp) hn
  have hk (z : Poly14 F) : (j.comp (path f)) z = 0 ↔ p ∣ z := by
    rw [RingHom.comp_apply,hj,path_dvd_iff]
  have hc (z : F) : (j.comp (path f)) (C z) =
      algebraMap K E (algebraMap F K z) := by
    rw [RingHom.comp_apply,path_C,hC]
    rfl
  have hq := (hk _).mpr h
  rw [Qmap] at hq
  simp only [Q,hc] at hq
  have han : Aniso (fun i => algebraMap F K (a i)) :=
    anisotropic_fractionRing_mvPolynomial 14 a ha
  by_contra hnt
  have hodd : Odd (Module.finrank K E) := Nat.odd_iff.mpr (by rw [hdim];omega)
  have hz := Curve.Springer.anisotropic_of_odd_finrank _ han hodd _ hq
  exact hi ((hk _).mp (congrFun hz i))

theorem even_factor [Infinite F] [NeZero (2 : F)] (ha : Aniso a)
    (h : BinaryRep (fun i => C (a i)) (chartRatio b) U V) (hc : Clean (chartRatio b) U V)
    (hp : Prime p) (hd : p ∣ normPoly a V) : 2 ∣ p.totalDegree := by
  obtain ⟨i,j,hij⟩ := hc p hp
  by_cases hi : p ∣ V i
  · have hu : ¬p ∣ U i := fun h' => hij (dvd_add (dvd_mul_of_dvd_left h' _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _))
    apply even_of_vector ha hp _ i hu
    rw [h.norm]
    exact dvd_mul_of_dvd_right hd _
  exact even_of_vector ha hp hd i hi

theorem clean_plane_factor [Infinite F] [NeZero (2 : F)] (ha : Aniso a)
    (h : BinaryRep (fun i => C (a i)) (chartRatio b) U V) (hc : Clean (chartRatio b) U V)
    (hnt : ¬ 4 ∣ (normPoly a V).totalDegree) :
    ∃ p : Poly14 F, Prime p ∧ OddAt p (normPoly a V) ∧
      ReducedPlane p (fun i => C (a i)) ∧ p.totalDegree % 4 = 2 := by
  obtain ⟨p,hp,hd,hm⟩ := prime_two_mod_four (d := normPoly a V) h.nz
    (fun p hp => even_factor ha h hc hp) hnt
  exact ⟨p,hp,hd,hc.odd_plane hp hd h.nz h.norm h.orth,hm⟩

end Kap15
