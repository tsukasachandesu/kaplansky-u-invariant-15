import QuadSteps
import Mathlib

/-! Polynomial obstructions on a sixteen-dimensional quadric. -/

namespace Kap15
open scoped BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R1.H2.R2.H2.R1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
lemma clear_denominators_fin {n : ℕ} {R L : Type*} [CommRing R] [IsDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (x y : Fin n → L) :
    ∃ (D : nonZeroDivisors R) (U V : Fin n → R),
      (∀ j, x j = IsLocalization.mk' L (U j) D) ∧
      (∀ j, y j = IsLocalization.mk' L (V j) D) := by
  classical
  have hx : ∀ j : Fin n, ∃ p : R × nonZeroDivisors R, x j = IsLocalization.mk' L p.1 p.2 :=
    fun j => by
      obtain ⟨p, hp⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (x j)
      exact ⟨p, hp.symm⟩
  have hy : ∀ j : Fin n, ∃ p : R × nonZeroDivisors R, y j = IsLocalization.mk' L p.1 p.2 :=
    fun j => by
      obtain ⟨p, hp⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (y j)
      exact ⟨p, hp.symm⟩
  choose px hpx using hx
  choose py hpy using hy
  let D : nonZeroDivisors R := (∏ j : Fin n, (px j).2) * (∏ j : Fin n, (py j).2)
  let Ux : Fin n → R := fun j =>
    (px j).1 * ((∏ k ∈ Finset.univ.erase j, ((px k).2 : R)) * (∏ k : Fin n, ((py k).2 : R)))
  let Vy : Fin n → R := fun j =>
    (py j).1 * ((∏ k : Fin n, ((px k).2 : R)) * (∏ k ∈ Finset.univ.erase j, ((py k).2 : R)))
  refine ⟨D, Ux, Vy, ?_, ?_⟩
  · intro j
    rw [hpx j, IsLocalization.mk'_eq_iff_eq]
    have hD : (D : R) = ((px j).2 : R) *
        ((∏ k ∈ Finset.univ.erase j, ((px k).2 : R)) * (∏ k : Fin n, ((py k).2 : R))) := by
      simp only [D, Submonoid.coe_mul, Submonoid.coe_finsetProd]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ((px k).2 : R)) (Finset.mem_univ j),
        mul_assoc]
    congr 1
    rw [hD]
    dsimp only [Ux]
    ring
  · intro j
    rw [hpy j, IsLocalization.mk'_eq_iff_eq]
    have hD : (D : R) = ((py j).2 : R) *
        ((∏ k : Fin n, ((px k).2 : R)) * (∏ k ∈ Finset.univ.erase j, ((py k).2 : R))) := by
      simp only [D, Submonoid.coe_mul, Submonoid.coe_finsetProd]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ((py k).2 : R)) (Finset.mem_univ j)]
      ring
    congr 1
    rw [hD]
    dsimp only [Vy]
    ring

lemma quadric_anisotropic_of_poly_obstruction {d : ℕ} {F : Type} [Field F] [NeZero (2 : F)]
    (a : Fin (2 * d + 1) → F)
    (b : Fin (2 * d + 2) → F)
    (hb : ∀ y : Fin (2 * d + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0)
    (hpoly :
      let R := MvPolynomial (Fin (2 * d)) F
      let p : R := MvPolynomial.C (b (Fin.last (2 * d + 1))) +
        ∑ k : Fin (2 * d), MvPolynomial.C (b k.castSucc.castSucc) * (MvPolynomial.X k : R) ^ 2
      ∀ U V : Fin (2 * d + 1) → R,
        MvPolynomial.C (b (Fin.castSucc (Fin.last (2 * d)))) *
          (∑ j, MvPolynomial.C (a j) * U j ^ 2) =
          p * (∑ j, MvPolynomial.C (a j) * V j ^ 2) →
        (∑ j, MvPolynomial.C (a j) * U j * V j) = 0 →
        U = 0 ∧ V = 0) :
    let R := MvPolynomial (Fin (2 * d)) F
    let L := FractionRing R
    let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last (2 * d)))))⁻¹ *
      (algebraMap F L (b (Fin.last (2 * d + 1))) +
        ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∀ z : Fin (2 * d + 1) → Q, (∑ j, algebraMap F Q (a j) * z j ^ 2) = 0 → z = 0 := by
  dsimp only
  set R := MvPolynomial (Fin (2 * d)) F
  set L := FractionRing R
  set idx1 : Fin (2 * d + 2) := Fin.castSucc (Fin.last (2 * d))
  set idx2 : Fin (2 * d + 2) := Fin.last (2 * d + 1)
  set p : R := MvPolynomial.C (b idx2) +
    ∑ k : Fin (2 * d), MvPolynomial.C (b k.castSucc.castSucc) * (MvPolynomial.X k : R) ^ 2
  set δ : L := -(algebraMap F L (b idx1))⁻¹ *
    (algebraMap F L (b idx2) +
      ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X k)) ^ 2)
  set Q := QuadraticAlgebra L δ 0
  have hb_nz : ∀ j, b j ≠ 0 := anisotropic_coeff_ne_zero b hb
  have hC_map : ∀ c : F, algebraMap R L (MvPolynomial.C c) = algebraMap F L c := fun _ => rfl
  have hp_map : algebraMap R L p =
      algebraMap F L (b idx2) +
        ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2 := by
    simp only [p, map_add, map_sum, map_mul, map_pow, hC_map]
  intro z hz
  have hre : (∑ j, algebraMap F L (a j) * (z j).re ^ 2) +
      δ * (∑ j, algebraMap F L (a j) * (z j).im ^ 2) = 0 := by
    have h1 := congrArg (QuadraticAlgebra.reₗ δ 0) hz
    rw [map_sum, map_zero] at h1
    have hterm : ∀ j : Fin (2 * d + 1),
        QuadraticAlgebra.reₗ δ 0 (algebraMap F Q (a j) * z j ^ 2) =
          algebraMap F L (a j) * (z j).re ^ 2 +
            δ * (algebraMap F L (a j) * (z j).im ^ 2) := by
      intro j
      have hmap : algebraMap F Q (a j) = algebraMap L Q (algebraMap F L (a j)) := rfl
      rw [hmap]
      change (algebraMap L (QuadraticAlgebra L δ 0) (algebraMap F L (a j)) * z j ^ 2).re = _
      simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
        add_zero]
      ring
    have hsum : (∑ j : Fin (2 * d + 1), QuadraticAlgebra.reₗ δ 0 (algebraMap F Q (a j) * z j ^ 2)) =
        (∑ j, algebraMap F L (a j) * (z j).re ^ 2) +
          δ * (∑ j, algebraMap F L (a j) * (z j).im ^ 2) := by
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hsum]
    exact h1
  have him : (∑ j, algebraMap F L (a j) * (z j).re * (z j).im) = 0 := by
    have h1 := congrArg (QuadraticAlgebra.imₗ δ 0) hz
    rw [map_sum, map_zero] at h1
    have hterm : ∀ j : Fin (2 * d + 1),
        QuadraticAlgebra.imₗ δ 0 (algebraMap F Q (a j) * z j ^ 2) =
          2 * (algebraMap F L (a j) * (z j).re * (z j).im) := by
      intro j
      have hmap : algebraMap F Q (a j) = algebraMap L Q (algebraMap F L (a j)) := rfl
      rw [hmap]
      change (algebraMap L (QuadraticAlgebra L δ 0) (algebraMap F L (a j)) * z j ^ 2).im = _
      simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, zero_mul, mul_zero,
        add_zero]
      ring
    have hsum : (∑ j : Fin (2 * d + 1), QuadraticAlgebra.imₗ δ 0 (algebraMap F Q (a j) * z j ^ 2)) =
        2 * (∑ j, algebraMap F L (a j) * (z j).re * (z j).im) := by
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
    rw [hsum] at h1
    have h2L : (2 : L) ≠ 0 := by
      have _ : NeZero (2 : L) := NeZero.nat_of_injective (n := 2) (algebraMap F L).injective
      exact NeZero.ne (2 : L)
    exact (mul_eq_zero.mp h1).resolve_left h2L
  obtain ⟨D, U, V, hU, hV⟩ := clear_denominators_fin (R := R) (L := L)
    (fun j => (z j).re) (fun j => (z j).im)
  have hD_ne : algebraMap R L (D : R) ≠ 0 := by
    intro h0
    have hD0 : (D : R) = 0 := IsFractionRing.injective R L (by simp [h0])
    exact nonZeroDivisors.ne_zero D.2 hD0
  have hU_mul : ∀ j, algebraMap R L (D : R) * (z j).re = algebraMap R L (U j) := by
    intro j
    rw [hU j, IsLocalization.mk'_spec' L (U j) D]
  have hV_mul : ∀ j, algebraMap R L (D : R) * (z j).im = algebraMap R L (V j) := by
    intro j
    rw [hV j, IsLocalization.mk'_spec' L (V j) D]
  have hrel1_L : algebraMap R L (MvPolynomial.C (b idx1) *
        (∑ j, MvPolynomial.C (a j) * U j ^ 2)) =
      algebraMap R L (p * (∑ j, MvPolynomial.C (a j) * V j ^ 2)) := by
    rw [map_mul, map_mul, map_sum, map_sum, hC_map, hp_map]
    have hsumU : (∑ j : Fin (2 * d + 1), algebraMap R L (MvPolynomial.C (a j) * U j ^ 2)) =
        (algebraMap R L (D : R)) ^ 2 * (∑ j, algebraMap F L (a j) * (z j).re ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hC_map, ← hU_mul j]
      ring
    have hsumV : (∑ j : Fin (2 * d + 1), algebraMap R L (MvPolynomial.C (a j) * V j ^ 2)) =
        (algebraMap R L (D : R)) ^ 2 * (∑ j, algebraMap F L (a j) * (z j).im ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hC_map, ← hV_mul j]
      ring
    rw [hsumU, hsumV]
    have hre' : (∑ j, algebraMap F L (a j) * (z j).re ^ 2) =
        -δ * (∑ j, algebraMap F L (a j) * (z j).im ^ 2) := by
      linear_combination hre
    have hb1_L : algebraMap F L (b idx1) ≠ 0 := by
      intro h0
      exact hb_nz idx1 ((algebraMap F L).injective (by simpa using h0))
    have hδb : algebraMap F L (b idx1) * (-δ) =
        algebraMap F L (b idx2) +
          ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2 := by
      have hneg : -δ = (algebraMap F L (b idx1))⁻¹ *
          (algebraMap F L (b idx2) +
            ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
        dsimp only [δ]
        ring
      rw [hneg, ← mul_assoc, mul_inv_cancel₀ hb1_L, one_mul]
    rw [hre']
    calc
      algebraMap F L (b idx1) *
          ((algebraMap R L (D : R)) ^ 2 * (-δ * ∑ j, algebraMap F L (a j) * (z j).im ^ 2))
        = (algebraMap F L (b idx1) * (-δ)) *
            ((algebraMap R L (D : R)) ^ 2 * ∑ j, algebraMap F L (a j) * (z j).im ^ 2) := by ring
      _ = _ := by rw [hδb]
  have hrel2_L : algebraMap R L (∑ j, MvPolynomial.C (a j) * U j * V j) = 0 := by
    rw [map_sum]
    have hsumUV : (∑ j : Fin (2 * d + 1), algebraMap R L (MvPolynomial.C (a j) * U j * V j)) =
        (algebraMap R L (D : R)) ^ 2 * (∑ j, algebraMap F L (a j) * (z j).re * (z j).im) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, hC_map, ← hU_mul j, ← hV_mul j]
      ring
    rw [hsumUV, him, mul_zero]
  have hrel1 : MvPolynomial.C (b idx1) * (∑ j, MvPolynomial.C (a j) * U j ^ 2) =
      p * (∑ j, MvPolynomial.C (a j) * V j ^ 2) :=
    IsFractionRing.injective R L hrel1_L
  have hrel2 : (∑ j, MvPolynomial.C (a j) * U j * V j) = 0 :=
    IsFractionRing.injective R L (by simpa using hrel2_L)
  obtain ⟨hU0, hV0⟩ := hpoly U V hrel1 hrel2
  funext j
  have hre0 : (z j).re = 0 := by
    have := hU_mul j
    rw [hU0, Pi.zero_apply, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hD_ne
  have him0 : (z j).im = 0 := by
    have := hV_mul j
    rw [hV0, Pi.zero_apply, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hD_ne
  exact QuadraticAlgebra.ext hre0 him0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R2.H3.R1.H2.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
open Polynomial

lemma anisotropic_polynomial {K I : Type*} [Field K] [Fintype I]
    (a : I → K) (ha : ∀ x : I → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) :
    ∀ x : I → K[X], (∑ i, C (a i) * x i ^ 2) = 0 → x = 0 := by
  classical
  intro x hx
  by_contra hne
  let s : Finset I := Finset.univ.filter fun i => x i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact hne (funext h)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let d : ℕ := s.sup fun i => (x i).natDegree
  let v : I → K := fun i => (x i).coeff d
  have hv_ne : v ≠ 0 := by
    obtain ⟨i, hi, hid⟩ := Finset.exists_mem_eq_sup s hs fun i => (x i).natDegree
    intro hv0
    have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hc : (x i).coeff (x i).natDegree = 0 := by
      have := congrFun hv0 i
      simpa [v, d, hid] using this
    exact leadingCoeff_ne_zero.mpr hxi hc
  have hcoeff : (∑ i, C (a i) * x i ^ 2).coeff (2 * d) = ∑ i, a i * v i ^ 2 := by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul]
    congr 1
    by_cases hxi : x i = 0
    · simp [v, hxi]
    · have hle : (x i).natDegree ≤ d :=
        Finset.le_sup (f := fun j => (x j).natDegree) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
      rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => (x i).coeff p * (x i).coeff q) (2 * d)]
      rw [Finset.sum_eq_single d]
      · have hdd : 2 * d - d = d := by omega
        rw [hdd]; simp [v, pow_two]
      · intro k hk hkd
        have hklt : k < 2 * d + 1 := Finset.mem_range.mp hk
        rcases lt_or_gt_of_ne hkd with hlt | hgt
        · have h2 : (x i).natDegree < 2 * d - k := by omega
          rw [coeff_eq_zero_of_natDegree_lt h2, mul_zero]
        · have h1 : (x i).natDegree < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt h1, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hx, coeff_zero] at hcoeff
  exact hv_ne (ha v hcoeff.symm)

lemma anisotropic_fractionRing {R F I : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype I]
    (a : I → R) (ha : ∀ x : I → R, (∑ i, a i * x i ^ 2) = 0 → x = 0) :
    ∀ x : I → F, (∑ i, algebraMap R F (a i) * x i ^ 2) = 0 → x = 0 := by
  classical
  intro x hx
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
  choose y hy using hd
  have hd_ne : algebraMap R F (d : R) ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr (nonZeroDivisors.ne_zero d.property)
  have hy' : ∀ i, algebraMap R F (y i) = algebraMap R F (d : R) * x i := fun i => by
    simpa [Algebra.smul_def] using hy i
  have hsum : (∑ i, a i * y i ^ 2) = 0 := by
    apply IsFractionRing.injective R F
    rw [map_sum, map_zero]
    have hterm : ∀ i, algebraMap R F (a i * y i ^ 2) =
        algebraMap R F (d : R) ^ 2 * (algebraMap R F (a i) * x i ^ 2) := fun i => by
      rw [map_mul, map_pow, hy' i]; ring
    simp only [hterm, ← Finset.mul_sum, hx, mul_zero]
  have hy0 : y = 0 := ha y hsum
  funext i
  have h := hy' i
  rw [hy0, Pi.zero_apply, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd_ne

lemma anisotropic_fractionRing_mvPolynomial :
    ∀ (m : ℕ) {K I : Type*} [Field K] [Fintype I] (a : I → K),
      (∀ x : I → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) →
      ∀ x : I → FractionRing (MvPolynomial (Fin m) K),
        (∑ i, algebraMap K (FractionRing (MvPolynomial (Fin m) K)) (a i) * x i ^ 2) = 0 → x = 0
  | 0, K, I, _, _, a, ha => by
    let e : MvPolynomial (Fin 0) K ≃+* K := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv
    have he_inj : Function.Injective e.toRingHom := e.injective
    let φ : FractionRing (MvPolynomial (Fin 0) K) →+* K := IsFractionRing.lift (g := e.toRingHom) he_inj
    have hφ : ∀ c : K, φ (algebraMap K _ c) = c := fun c => by
      change IsFractionRing.lift (g := e.toRingHom) he_inj
        (algebraMap (MvPolynomial (Fin 0) K) _ (MvPolynomial.C c)) = c
      rw [IsFractionRing.lift_algebraMap]
      exact (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).commutes c
    intro x hx
    have hx' : (∑ i, a i * (φ (x i)) ^ 2) = 0 := by
      have h := congrArg φ hx
      simpa only [map_sum, map_mul, map_pow, map_zero, hφ] using h
    have h0 := ha (fun i => φ (x i)) hx'
    funext i
    exact φ.injective (by simpa using congrFun h0 i)
  | m + 1, K, I, _, _, a, ha => by
    let R := MvPolynomial (Fin (m + 1)) K
    let L := FractionRing R
    let R0 := MvPolynomial (Fin m) K
    let F0 := FractionRing R0
    have ha0 : ∀ x : I → F0, (∑ i, algebraMap K F0 (a i) * x i ^ 2) = 0 → x = 0 :=
      anisotropic_fractionRing_mvPolynomial m a ha
    have haP : ∀ x : I → F0[X], (∑ i, C (algebraMap K F0 (a i)) * x i ^ 2) = 0 → x = 0 :=
      anisotropic_polynomial (fun i => algebraMap K F0 (a i)) ha0
    let e : R ≃ₐ[K] Polynomial R0 := MvPolynomial.finSuccEquiv K m
    let φ : R →+* F0[X] := (Polynomial.mapRingHom (algebraMap R0 F0)).comp e.toRingHom
    have hφ_inj : Function.Injective φ :=
      (Polynomial.map_injective _ (IsFractionRing.injective R0 F0)).comp e.injective
    have hφ_C : ∀ c : K, φ (MvPolynomial.C c) = C (algebraMap K F0 c) := fun c => by
      change Polynomial.map (algebraMap R0 F0) (e (MvPolynomial.C c)) = _
      rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        Polynomial.map_C, IsScalarTower.algebraMap_apply K R0 F0]
      rfl
    have haR : ∀ x : I → R, (∑ i, MvPolynomial.C (a i) * x i ^ 2) = 0 → x = 0 := by
      intro x hx
      have hx' : (∑ i, C (algebraMap K F0 (a i)) * (φ (x i)) ^ 2) = 0 := by
        have h := congrArg φ hx
        simpa only [map_sum, map_mul, map_pow, map_zero, hφ_C] using h
      have h0 := haP (fun i => φ (x i)) hx'
      funext i
      exact hφ_inj (by simpa using congrFun h0 i)
    have hC_map : ∀ i, algebraMap R L (MvPolynomial.C (a i)) = algebraMap K L (a i) := fun i => by
      rw [IsScalarTower.algebraMap_apply K R L]; rfl
    intro x hx
    have hx' : (∑ i, algebraMap R L (MvPolynomial.C (a i)) * x i ^ 2) = 0 := by
      simpa only [hC_map] using hx
    exact anisotropic_fractionRing (F := L) (fun i => MvPolynomial.C (a i)) haR x hx'


/-- Extension by indeterminates alone cannot account for a first isotropic vector. -/
theorem aniso_polynomial {F : Type} [Field F] {a : Fin 15 → F} (h : Aniso a) :
    Aniso (fun i => MvPolynomial.C (a i) : Fin 15 → Poly14 F) := by
  intro x hx
  let j := algebraMap (Poly14 F) (Rat14 F)
  have hp := congrArg j hx
  simp only [map_sum, map_mul, map_pow, map_zero] at hp
  have ht := anisotropic_fractionRing_mvPolynomial 14 a h (fun i => j (x i)) hp
  funext i
  exact IsFractionRing.injective (Poly14 F) (Rat14 F)
    ((congrFun ht i).trans (map_zero _).symm)

end Kap15
