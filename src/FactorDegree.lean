import LossDegree

/-!
# Detecting a prime of degree two modulo four

If all prime divisors have even degree, square factors contribute
multiples of four. Thus a total degree not divisible by four detects
an odd-multiplicity prime of degree two modulo four.
-/

namespace Kap15.Subform
open MvPolynomial
variable {F : Type} [Field F] {m : ℕ}
variable {d : Poly F m}

theorem all_degrees {r : ℕ} (hd : d ≠ 0)
    (hp : ∀ p : Poly F m, Prime p → p ∣ d → r ∣ p.totalDegree) :
    r ∣ d.totalDegree := by
  induction d using (wellFounded_dvdNotUnit (α := Poly F m)).induction with
  | h d ih =>
    by_cases hu : IsUnit d
    · obtain ⟨k,_,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
      simp
    obtain ⟨p,hpi,e,he⟩ := WfDvdMonoid.exists_irreducible_factor hu hd
    have he₀ : e ≠ 0 := fun hz => hd (by rw [he,hz,mul_zero])
    have hlt : DvdNotUnit e d := ⟨he₀,p,hpi.not_isUnit,he.trans (mul_comm _ _)⟩
    have heu : r ∣ e.totalDegree := ih e hlt he₀ fun q hq hqe =>
      hp q hq (by rw [he];exact dvd_mul_of_dvd_right hqe p)
    have hpu := hp p hpi.prime ⟨e,he⟩
    rw [he,totalDegree_mul_of_isDomain hpi.ne_zero he₀]
    exact dvd_add hpu heu

theorem prime_two_mod_four (hd : d ≠ 0)
    (hp : ∀ p : Poly F m, Prime p → p ∣ d → 2 ∣ p.totalDegree)
    (hnt : ¬ 4 ∣ d.totalDegree) :
    ∃ p : Poly F m, Prime p ∧ OddAt p d ∧ p.totalDegree % 4 = 2 := by
  obtain ⟨s,e,hs,he,hse,hfree⟩ := extract_squares hd
  have hs₂ := all_degrees hs (r := 2) fun p hq hps =>
    hp p hq (by rw [hse];exact dvd_mul_of_dvd_left (dvd_pow hps (by decide : (2:ℕ) ≠ 0)) _)
  by_contra! h
  apply hnt
  have he₄ : 4 ∣ e.totalDegree := by
    apply all_degrees he
    intro p hq hpe
    have h₂ := hp p hq (by rw [hse];exact dvd_mul_of_dvd_right hpe _)
    obtain ⟨k,hk⟩ := hpe
    have hpk : ¬p ∣ k := by
      rintro ⟨t,ht⟩
      exact hfree p hq ⟨t,by rw [hk,ht,sq,mul_assoc]⟩
    have ho : OddAt p d := ⟨1,s,k,one_ne_zero,hs,hpk,by rw [hse,hk];ring⟩
    have := h p hq ho
    omega
  rw [hse,sq,totalDegree_mul_of_isDomain (mul_ne_zero hs hs) he,
    totalDegree_mul_of_isDomain hs hs]
  omega

end Kap15.Subform
