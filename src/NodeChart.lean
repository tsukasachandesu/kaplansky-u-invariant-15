import LineChart

/-!
# The branch divisor and its local coordinates
-/

namespace Kap15.Subform
open Polynomial in
theorem monic_prime {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    (j : A →+* K) (hj : Function.Injective j) {D : A} (hd : ∀ z : K, z^2 ≠ j D) :
    Prime (X^2-C D) := by
  let f := mapRingHom j
  let m : A[X] := X^2-C D
  have hmo : m.Monic := monic_X_pow_sub_C _ (by decide)
  have hmf : f m = X^2-C (j D) := by
    change (X^2-C D).map j = _
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
  have hprime : Prime (f m) := hmf.symm ▸
    (X_pow_sub_C_irreducible_of_prime Nat.prime_two hd).prime
  have h (x : A[X]) : f m ∣ f x ↔ m ∣ x := map_dvd_map j hj hmo
  have hm : Prime m := by
    refine ⟨hmo.ne_zero,fun he => hprime.not_isUnit (he.map f),?_⟩
    intro x y hxy
    have hxy' := (h _).mpr hxy
    rw [map_mul] at hxy'
    exact (hprime.dvd_or_dvd hxy').imp (h x).mp (h y).mp
  exact hm

open MvPolynomial
variable {F : Type} [Field F] {m : ℕ}

theorem gen_prime [Infinite F] [NeZero (2 : F)] {b : Fin (m+2) → F} {c : F}
    (hb : ∀ i, b i ≠ 0) (hc : c ≠ 0) : Prime (gen b c) := by
  let e := finSuccEquiv F (m+1)
  let A := Poly F (m+1)
  let K := Rat F (m+1)
  let j := algebraMap A K
  let i := algebraMap F K
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) i.injective
  have hC (x : F) : j (C x) = i x := rfl
  let d := fun i : Fin (m+1) => b i.succ
  let k := -(b 0)⁻¹
  have hk : k ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hb 0))
  let D := C k * gen d c
  have hd : ∀ z : K, z^2 ≠ j D := by
    dsimp only [D]; rw [map_mul,hC]
    exact gen_not_sq (fun l => hb l.succ) hc hk
  have he : Polynomial.X^2 - Polynomial.C D =
      Polynomial.C (C (b 0)⁻¹) * e (gen b c) := by
    rw [show e (gen b c) = _ from succ_gen b c]
    dsimp only [D,d,k]
    rw [map_mul,map_neg,map_neg,mul_add,← mul_assoc,← map_mul,← map_mul,
      inv_mul_cancel₀ (hb 0),map_one,map_one]
    ring
  have hp := monic_prime j (IsFractionRing.injective A K) hd
  rw [he] at hp
  have hu : IsUnit (Polynomial.C (C (b 0)⁻¹) : Polynomial A) :=
    ((inv_ne_zero (hb 0)).isUnit.map C).map Polynomial.C
  exact (MulEquiv.prime_iff e).mp
    ((prime_mul_iff.mp hp).resolve_left (fun h => h.1.not_isUnit hu)).2

end Kap15.Subform

namespace Kap15.Line
open Subform
variable {F : Type} [Field F] {b : Fin 16 → F}

theorem branch_prime [Infinite F] [NeZero (2 : F)] (hb : Aniso b) : Prime (chartRatio b) := by
  rw [chartRatio_gen]
  exact gen_prime (m := 12) (fun i => mul_ne_zero
    (inv_ne_zero (anisotropic_coeff_ne_zero b hb _)) (anisotropic_coeff_ne_zero b hb _))
    (neg_ne_zero.mp (const_ne hb))

noncomputable abbrev inc (b : Fin 16 → F) : Poly14 F →ₐ[F] Quad b :=
  Hilbert.inclusion (m := 13) b

theorem omega_sq (b : Fin 16 → F) :
    (QuadraticAlgebra.omega : Quad b)^2 = -inc b (chartRatio b) := by
  have h : (QuadraticAlgebra.omega : Quad b)^2 =
      algebraMap (Rat14 F) (Quad b) (rad b) := by
    simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap
      (a := rad b) (b := (0 : Rat14 F)))
  rw [h]
  change _ = -algebraMap (Rat14 F) (Quad b) (algebraMap (Poly14 F) (Rat14 F) (chartRatio b))
  rw [chartRatio_rad,map_neg,neg_neg]

theorem inc_injective (b : Fin 16 → F) : Function.Injective (inc b) := by
  intro u v h
  exact IsFractionRing.injective (Poly14 F) (Rat14 F) (congrArg QuadraticAlgebra.re h)

theorem den_pair (b : Fin 16 → F) (x : Quad b) :
    ∃ d : Poly14 F, d ≠ 0 ∧ ∃ u v : Poly14 F,
      x * inc b d = inc b u + QuadraticAlgebra.omega * inc b v := by
  let j := algebraMap (Poly14 F) (Rat14 F)
  obtain ⟨a,c,hc,he⟩ := IsFractionRing.div_surjective (Poly14 F) x.re
  obtain ⟨r,t,ht,hf⟩ := IsFractionRing.div_surjective (Poly14 F) x.im
  have h1 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have h2 : t ≠ 0 := nonZeroDivisors.ne_zero ht
  have ha := (div_eq_iff ((map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr h1)).mp he
  have hr := (div_eq_iff ((map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr h2)).mp hf
  change j a = x.re * j c at ha
  change j r = x.im * j t at hr
  refine ⟨c*t,mul_ne_zero h1 h2,a*t,r*c,?_⟩
  change x * algebraMap (Rat14 F) (Quad b) (j (c*t)) =
    algebraMap (Rat14 F) (Quad b) (j (a*t)) + QuadraticAlgebra.omega *
      algebraMap (Rat14 F) (Quad b) (j (r*c))
  apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,ha,hr] <;> ring

end Kap15.Line
#print axioms Kap15.Line.branch_prime
#print axioms Kap15.Line.den_pair
