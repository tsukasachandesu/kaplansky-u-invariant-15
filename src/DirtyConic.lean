import PencilPivot
import UnivariateNorm

/-!
# A common divisor of the conjugate products

At a univariate prime, if the vectors do not have a common factor,
one of the two values of the quadratic root kills the whole vector.
A representative of this root of degree below the prime degree provides
a norm small enough for descent.
-/

namespace Kap15.Subform
open Polynomial
variable {K : Type} [Field K] {n : ℕ} {U V : Fin n → K[X]} {b p : K[X]}

theorem bad_divisor (hp : Prime p) (hd : ∀ i j, p ∣ mixed b U V i j) :
    (∀ j, p ∣ U j) ∧ (∀ j, p ∣ V j) ∨
      ∃ r : K[X], r.natDegree < p.natDegree ∧ p ∣ r^2+b ∧
        (∀ j, p ∣ r * U j - (-b) * V j) ∧ ∀ j, p ∣ r * V j - 1 * U j := by
  by_cases hv : ∀ i, p ∣ V i
  · left
    refine ⟨fun i => ?_,hv⟩
    have h := dvd_sub (hd i i) (dvd_mul_of_dvd_right (hv i) (b * V i))
    unfold mixed at h
    rw [add_sub_cancel_right] at h
    exact (hp.dvd_or_dvd h).elim id id
  push Not at hv
  obtain ⟨i,hi⟩ := hv
  obtain ⟨u,v,hu⟩ := hp.coprime_iff_not_dvd.mpr hi
  let r := U i * v % p
  have hr : p * (U i * v / p) + r = U i * v := EuclideanDomain.div_add_mod _ _
  have hri : p ∣ r*V i - U i := by
    refine ⟨-((U i * v / p) * V i + u * U i),?_⟩
    linear_combination V i * hr + U i * hu
  have hrv (j) : p ∣ r * V j - 1 * U j := by
    have hdet : p ∣ (V i * U j - U i * V j)^2 := by
      have e : (V i * U j - U i * V j)^2 =
          V i ^ 2 * mixed b U V j j + V j ^ 2 * mixed b U V i i -
          (2 * V i * V j) * mixed b U V i j := by unfold mixed;ring
      rw [e]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (hd j j) _)
        (dvd_mul_of_dvd_right (hd i i) _)) (dvd_mul_of_dvd_right (hd i j) _)
    have h := dvd_sub (dvd_mul_of_dvd_left hri (V j)) (hp.dvd_of_dvd_pow hdet)
    have he : V i * (r * V j - 1 * U j) =
        (r*V i - U i)*V j - (V i * U j - U i * V j) := by ring
    rw [←he] at h
    exact (hp.dvd_or_dvd h).resolve_left hi
  have hru (j) : p ∣ r * U j - (-b) * V j := by
    have h := dvd_add (dvd_mul_of_dvd_left hri (U j)) (hd i j)
    have he : V i * (r * U j - (-b) * V j) =
        (r*V i - U i)*U j + mixed b U V i j := by unfold mixed;ring
    rw [←he] at h
    exact (hp.dvd_or_dvd h).resolve_left hi
  have h := dvd_add (dvd_mul_of_dvd_right hri r) (hru i)
  rw [show r*(r*V i-U i)+(r*U i-(-b)*V i) = V i * (r^2+b) by ring] at h
  exact Or.inr ⟨r,natDegree_mod_lt _ hp.irreducible.natDegree_pos.ne',
    (hp.dvd_or_dvd h).resolve_left hi,hru,hrv⟩

theorem small_norm (hb : b.natDegree ≤ 2) (hn : ∀ t r : K, r^2 + b.eval t ≠ 0)
    (hp : Prime p) {r : K[X]} (hr : r.natDegree < p.natDegree) (h : p ∣ r^2+b) :
    r^2 + b ≠ 0 ∧ (r^2 + b).natDegree < 2 * p.natDegree := by
  have hval (t : K) : (r^2 + b).eval t ≠ 0 := by
    rw [eval_add,eval_pow]
    exact hn _ _
  have hp₂ : 1 < p.natDegree := by
    by_contra! he
    have hdeg : p.degree = 1 := by
      rw [degree_eq_natDegree hp.ne_zero,show p.natDegree = 1 by omega]
      rfl
    obtain ⟨t,ht⟩ := exists_root_of_degree_eq_one hdeg
    obtain ⟨u,hu⟩ := h
    apply hval t
    rw [hu,eval_mul,show p.eval t = 0 from ht,zero_mul]
  refine ⟨fun e => hval 0 (by rw [e,eval_zero]),?_⟩
  have hdeg := natDegree_add_le (r^2) b
  have hpow : (r^2).natDegree ≤ 2 * r.natDegree := natDegree_pow_le
  omega

end Kap15.Subform
