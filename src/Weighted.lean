import PolynomialStep

/-!
# Weighted Cassels descent with fixed orthogonality constraints

The polynomial reflection below follows the classical proof of the
Cassels--Pfister theorem. The unweighted treatment in the local
PfisterPythagorasNumber reduction (Cassels.lean, @PythonProgrammer77)
motivated the choice of numerator and denominator. Here the weights
are arbitrary anisotropic coefficients and the descent preserves
every prescribed constant linear equation.
-/

namespace Kap15.Subform
open Polynomial

variable {n r : ℕ}

section Identities
variable {R : Type*} [CommRing R]

def Q (a x : Fin n → R) : R := ∑ i, a i * x i ^ 2
def B (a x y : Fin n → R) : R := ∑ i, a i * x i * y i

theorem Bsym (a x y : Fin n → R) : B a x y = B a y x := by
  unfold B
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Bself (a x : Fin n → R) : B a x x = Q a x := by
  simp only [B, Q, pow_two, mul_assoc]

theorem Bline (a x y z : Fin n → R) (d e : R) :
    B a x (fun i => d * y i - e * z i) = d * B a x y - e * B a x z := by
  simp only [B, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Qline (a x y : Fin n → R) (d e : R) :
    Q a (fun i => d * x i - e * y i) =
    d ^ 2 * Q a x - 2 * d * e * B a x y + e ^ 2 * Q a y := by
  simp only [Q, B, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Qmul (a x : Fin n → R) (d : R) :
    Q a (fun i => d * x i) = d ^ 2 * Q a x := by
  simp only [Q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Bmul (a x y : Fin n → R) (d : R) :
    B a x (fun i => d * y i) = d * B a x y := by
  simp only [B, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Qmap {S : Type*} [CommRing S] (f : R →+* S) (a x : Fin n → R) :
    f (Q a x) = Q (fun i => f (a i)) (fun i => f (x i)) := by
  simp only [Q, map_sum, map_pow, map_mul]

theorem Bmap {S : Type*} [CommRing S] (f : R →+* S) (a x y : Fin n → R) :
    f (B a x y) = B (fun i => f (a i)) (fun i => f (x i)) (fun i => f (y i)) := by
  simp only [B, map_sum, map_mul]

end Identities

variable {K : Type*} [Field K]

theorem leading_square {p : K[X]} {d : ℕ} (h : p.natDegree ≤ d) :
    (p ^ 2).coeff (2 * d) = p.coeff d ^ 2 := by
  rw [sq, sq, coeff_mul, Finset.sum_eq_single (d, d)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : d < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h h1), zero_mul]
    · have h2 : d < x.2 := by
        by_contra h2
        apply hne
        ext <;> omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h h2), mul_zero]
  · intro hd
    exact (hd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp; omega))).elim

/-- A bound on the degree of a norm bounds every coordinate. -/
theorem degree_of_Q {a : Fin n → K}
    (ha : ∀ x, Q a x = 0 → x = 0) (p : Fin n → K[X]) (i : Fin n) :
    2 * (p i).natDegree ≤ (Q (fun j => C (a j)) p).natDegree := by
  classical
  let D := Finset.univ.sup (fun j => (p j).natDegree)
  have hle (j : Fin n) : (p j).natDegree ≤ D :=
    Finset.le_sup (f := fun k => (p k).natDegree) (Finset.mem_univ j)
  refine le_trans (Nat.mul_le_mul_left 2 (hle i)) ?_
  by_cases hD : D = 0
  · simp [hD]
  apply le_natDegree_of_ne_zero
  have hc : (Q (fun j => C (a j)) p).coeff (2 * D) =
      Q a (fun j => (p j).coeff D) := by
    unfold Q
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, leading_square (hle j)]
  rw [hc]
  intro hz
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
    (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨i, Finset.mem_univ _⟩)
    (fun k => (p k).natDegree)
  change D = _ at hj
  have hj0 : p j ≠ 0 := fun e => hD (hj.trans (by simp [e]))
  exact leadingCoeff_ne_zero.mpr hj0 (by
    simpa only [leadingCoeff, Pi.zero_apply, hj] using congrFun (ha _ hz) j)

/-- Polynomial division in a constant linear subspace stays in the subspace. -/
theorem orth_div {a x : Fin n → K} {p : Fin n → K[X]} {d : K[X]}
    (hd : d ≠ 0) (hn : d.natDegree ≠ 0)
    (orth : B (fun j => C (a j)) (fun j => C (x j)) p = 0) :
    B (fun j => C (a j)) (fun j => C (x j)) (fun i => p i / d) = 0 := by
  let g := fun i => p i / d
  let s := fun i => p i % d
  let A := fun j => C (a j)
  let X₀ := fun j => C (x j)
  have hs : s = fun i => 1 * p i - d * g i := by
    funext i
    dsimp only [g, s]
    rw [one_mul, eq_sub_iff_add_eq, add_comm, EuclideanDomain.div_add_mod]
  have he : B A X₀ s = -(d * B A X₀ g) := by
    rw [hs, Bline, show B A X₀ p = 0 from orth]; ring
  have hlt : (B A X₀ s).natDegree ≤ d.natDegree - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    change (C (a j) * C (x j) * (p j % d)).natDegree ≤ _
    rw [← map_mul]
    exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (natDegree_mod_lt _ hn))
  have hzero : B A X₀ s = 0 := by
    by_contra h
    have hle := natDegree_le_of_dvd (show d ∣ B A X₀ s by rw [he]; exact dvd_neg.mpr (dvd_mul_right _ _)) h
    omega
  rw [hzero, eq_neg_iff_add_eq_zero, zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left hd


/-- Weighted one-variable Cassels descent, keeping all prescribed orthogonals. -/
theorem cassels {a : Fin n → K} (ha : ∀ x, Q a x = 0 → x = 0)
    (w : Fin r → Fin n → K) (f : K[X]) (d : K[X]) (p : Fin n → K[X])
    (hd : d ≠ 0) (hp : Q (fun i => C (a i)) p = f * d ^ 2)
    (orth : ∀ t, B (fun i => C (a i)) (fun i => C (w t i)) p = 0) :
    ∃ y : Fin n → K[X], Q (fun i => C (a i)) y = f ∧
      ∀ t, B (fun i => C (a i)) (fun i => C (w t i)) y = 0 := by
  let A := fun i => C (a i)
  let W := fun t i => C (w t i)
  by_cases hdeg : d.natDegree = 0
  · have hconst := eq_C_of_natDegree_eq_zero hdeg
    have hn : d.coeff 0 ≠ 0 := fun h => hd (hconst.trans (by rw [h, map_zero]))
    let e : K[X] := C (d.coeff 0)⁻¹
    have he : e * d = 1 := by
      calc
        e * d = e * C (d.coeff 0) := congrArg (e * ·) hconst
        _ = 1 := by rw [show e = C (d.coeff 0)⁻¹ from rfl, ← map_mul, inv_mul_cancel₀ hn, map_one]
    refine ⟨fun i => e * p i, ?_, fun t => ?_⟩
    · rw [Qmul, hp, mul_left_comm, ← mul_pow, he, one_pow, mul_one]
    · rw [Bmul, orth t, mul_zero]
  let g := fun i => p i / d
  let s := fun i => p i % d
  have hg : ∀ t, B A (W t) g = 0 := fun t => orth_div hd hdeg (orth t)
  have hs : s = fun i => 1 * p i - d * g i := by
    funext i
    dsimp only [s, g]
    rw [one_mul, eq_sub_iff_add_eq, add_comm, EuclideanDomain.div_add_mod]
  by_cases hzero : s = 0
  · have he : p = fun i => d * g i := by
      funext i
      have h := congrFun (hzero.symm.trans hs) i
      exact sub_eq_zero.mp (by simpa using h.symm : p i - d * g i = 0)
    refine ⟨g, ?_, hg⟩
    rw [he, Qmul, mul_comm f] at hp
    exact mul_left_cancel₀ (pow_ne_zero 2 hd) hp
  let u := Q A g - f
  let b := B A p g - f * d
  let e := d * u - 2 * b
  let y := fun i => u * p i - 2 * b * g i
  have he : Q A s = d * e := by
    rw [hs, Qline, show Q A p = f * d ^ 2 from hp]
    dsimp only [e, u, b]; ring
  have he0 : e ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact hzero (anisotropic_polynomial a ha s he)
  have hde : e.natDegree < d.natDegree := by
    have hl : (Q A s).natDegree ≤ 2 * (d.natDegree - 1) := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
      exact Nat.mul_le_mul_left 2 (Nat.le_sub_one_of_lt (natDegree_mod_lt _ hdeg))
    rw [he, natDegree_mul hd he0] at hl
    omega
  have hy : Q A y = f * e ^ 2 := by
    dsimp only [y]
    rw [Qline, show Q A p = f * d ^ 2 from hp]
    dsimp only [e, u, b]; ring
  have wy : ∀ t, B A (W t) y = 0 := by
    intro t
    dsimp only [y]
    rw [Bline, hg t, show B A (W t) p = 0 from orth t]; ring
  exact cassels ha w f e y he0 hy wy
termination_by d.natDegree

/-- Splitting the two coefficients of a quadratic polynomial represented
in a constant subspace. -/
theorem split_two [NeZero (2 : K)] {a : Fin n → K} (ha : ∀ x, Q a x = 0 → x = 0)
    (w : Fin r → Fin n → K) (b c : K) (d : K[X]) (p : Fin n → K[X])
    (hd : d ≠ 0) (hp : Q (fun i => C (a i)) p = (C b * X^2 + C c) * d ^ 2)
    (orth : ∀ t, B (fun i => C (a i)) (fun i => C (w t i)) p = 0) :
    ∃ y z : Fin n → K, Q a y = b ∧ Q a z = c ∧ B a y z = 0 ∧
      (∀ t, B a (w t) y = 0) ∧ (∀ t, B a (w t) z = 0) := by
  obtain ⟨u, hu, hwu⟩ := cassels ha w _ d p hd hp orth
  let y := fun i => (u i).coeff 1
  let z := fun i => (u i).coeff 0
  have hdeg : (C b * X^2 + C c).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le (by exact (natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  have hlin (i : Fin n) : u i = C (y i) * X + C (z i) := by
    apply eq_X_add_C_of_natDegree_le_one
    have hi := degree_of_Q ha u i
    rw [hu] at hi
    omega
  have he : C (Q a y) * X^2 + C (2 * B a y z) * X + C (Q a z) =
      C b * X^2 + C c := by
    rw [← hu]
    simp only [Q, B, map_sum, map_mul, map_pow, map_ofNat, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hlin]; ring
  have h1 := congrArg (fun v : K[X] => v.coeff 1) he
  have h2 := congrArg (fun v : K[X] => v.coeff 2) he
  have h0 := congrArg (fun v : K[X] => v.coeff 0) he
  have ho (t : Fin r) (l : ℕ) : B a (w t) (fun i => (u i).coeff l) = 0 := by
    have h := congrArg (fun v : K[X] => v.coeff l) (hwu t)
    simp only [B, finsetSum_coeff, ← map_mul, coeff_C_mul, coeff_zero] at h
    exact h
  refine ⟨y, z, ?_, ?_, ?_, fun t => ho t 1, fun t => ho t 0⟩
  · simpa [coeff_C_mul_X_pow, coeff_C] using h2
  · simpa [coeff_C_mul_X_pow, coeff_C] using h0
  · apply (mul_eq_zero.mp (show 2 * B a y z = 0 by
      simpa [coeff_C_mul_X_pow, coeff_C] using h1)).resolve_left (NeZero.ne (2 : K))

end Kap15.Subform
