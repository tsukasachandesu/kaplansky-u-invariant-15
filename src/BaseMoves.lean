import Weighted

/-!
# Replacing a represented constant by a vector over the ground field

A reflection over a larger field fixes all previously extracted constant
orthogonal vectors. Specialization at a point outside a single denominator
provides the target for this reflection.
-/

namespace Kap15.Subform

variable {n r m : ℕ}

section Field
variable {K : Type*} [Field K]

/-- A reflection fixing the prescribed orthogonals sends the first vector
to the constant vector, leaving its companion orthogonal to that vector. -/
theorem move_ortho {a : Fin n → K} (ha : ∀ x, Q a x = 0 → x = 0)
    (w : Fin r → Fin n → K) (y z v : Fin n → K)
    (he : Q a y = Q a v) (hyz : B a y z = 0)
    (hy : ∀ t, B a (w t) y = 0) (hz : ∀ t, B a (w t) z = 0)
    (hv : ∀ t, B a (w t) v = 0) :
    ∃ z' : Fin n → K, Q a z' = Q a z ∧ B a v z' = 0 ∧ ∀ t, B a (w t) z' = 0 := by
  by_cases heq : y = v
  · exact ⟨z, rfl, heq ▸ hyz, hz⟩
  let d := fun i => 1 * y i - 1 * v i
  have hd : Q a d ≠ 0 := by
    intro h
    apply heq
    funext i
    have hi := congrFun (ha d h) i
    exact sub_eq_zero.mp (by simpa [d] using hi : y i - v i = 0)
  have hz' : B a z d = -B a v z := by
    dsimp only [d]
    rw [Bline, Bsym a z y, hyz, Bsym a z v]; ring
  have hv' : 2 * B a v d = -Q a d := by
    dsimp only [d]
    rw [Bline, Qline, he, Bself, Bsym a v y]; ring
  let c := 2 * B a z d / Q a d
  have hc : c * Q a d = 2 * B a z d := div_mul_cancel₀ _ hd
  refine ⟨fun i => 1 * z i - c * d i, ?_, ?_, fun t => ?_⟩
  · rw [Qline]
    linear_combination c * hc
  · rw [Bline, one_mul]
    apply mul_left_cancel₀ hd
    rw [mul_sub, mul_zero]
    rw [← mul_assoc (Q a d) c, mul_comm (Q a d) c, hc, hz']
    linear_combination B a v z * hv'
  · have h : B a (w t) d = 0 := by
      dsimp only [d]
      rw [Bline, hy, hv]; ring
    rw [Bline, hz, h]; ring

/-- Size of a pairwise orthogonal system with nonzero norms. -/
def Frame (a : Fin n → K) (w : Fin r → Fin n → K) : Prop :=
  (∀ i, Q a (w i) ≠ 0) ∧ ∀ i j, i ≠ j → B a (w i) (w j) = 0

theorem Frame.insert {a : Fin n → K} {w : Fin r → Fin n → K} (h : Frame a w)
    (v : Fin n → K) (hv : Q a v ≠ 0) (ho : ∀ t, B a (w t) v = 0) :
    Frame a (Fin.cons v w) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hv
    | succ j => simpa using h.1 j
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rename_i j
      rw [Bsym]
      simpa using ho j
    · rename_i i
      simpa using ho i
    · rename_i i j
      simpa using h.2 i j (fun e => hij (congrArg Fin.succ e))

theorem Frame.bound {a : Fin n → K} {w : Fin r → Fin n → K} (h : Frame a w) : r ≤ n := by
  have lin : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have zero : B a (w t) (∑ j, g j • w j) = 0 := by rw [hg]; simp [B]
    have aux : B a (w t) (∑ j, g j • w j) = ∑ j, g j * B a (w t) (w j) := by
      simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [aux, Finset.sum_eq_single t, Bself] at zero
    · exact (mul_eq_zero.mp zero).resolve_right (h.1 t)
    · exact fun j _ hj => by rw [h.2 t j (Ne.symm hj), mul_zero]
    · simp
  simpa [Module.finrank_pi] using lin.fintype_card_le_finrank

end Field

section Rational
open MvPolynomial
variable {F : Type} [Field F]
abbrev Poly (F : Type) [Field F] (m : ℕ) := MvPolynomial (Fin m) F
abbrev Rat (F : Type) [Field F] (m : ℕ) := FractionRing (Poly F m)

/-- Cleared-denominator representation in the orthogonal complement of w. -/
def Rep (a : Fin n → F) (w : Fin r → Fin n → F) (f : Poly F m) : Prop :=
  ∃ (d : Poly F m) (p : Fin n → Poly F m), d ≠ 0 ∧
    Q (fun i => C (a i)) p = f * d^2 ∧
    ∀ t, B (fun i => C (a i)) (fun i => C (w t i)) p = 0

theorem of_rat {a : Fin n → F} {w : Fin r → Fin n → F} {f : Poly F m}
    (y : Fin n → Rat F m)
    (hy : Q (fun i => algebraMap F (Rat F m) (a i)) y = algebraMap (Poly F m) (Rat F m) f)
    (ho : ∀ t, B (fun i => algebraMap F (Rat F m) (a i))
      (fun i => algebraMap F (Rat F m) (w t i)) y = 0) : Rep a w f := by
  let j := algebraMap (Poly F m) (Rat F m)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Poly F m)) y
  choose p hp using hd
  have hp' : (fun i => j (p i)) = fun i => j d * y i := by
    funext i
    simpa [j, Algebra.smul_def] using hp i
  have hinj := IsFractionRing.injective (Poly F m) (Rat F m)
  have hj : ∀ x : F, j (C x) = algebraMap F (Rat F m) x := fun _ => rfl
  refine ⟨d, p, nonZeroDivisors.ne_zero d.property, hinj ?_, fun t => hinj ?_⟩
  · change j _ = j _
    rw [Qmap, hp', Qmul, map_mul, map_pow, mul_comm (j f)]
    simp only [hj, hy, j]
  · change j _ = j _
    rw [Bmap, hp', Bmul, map_zero]
    simp only [hj, ho t, mul_zero]

theorem specialize [Infinite F] {a : Fin n → F} {w : Fin r → Fin n → F}
    {b : F} (h : Rep a w (C b : Poly F m)) :
    ∃ y, Q a y = b ∧ ∀ t, B a (w t) y = 0 := by
  obtain ⟨d, p, hd, he, ho⟩ := h
  obtain ⟨t, ht⟩ : ∃ t : Fin m → F, eval t d ≠ 0 := by
    by_contra! hz
    exact hd (MvPolynomial.funext (fun x => by rw [hz, map_zero]))
  let v := fun i => eval t (p i)
  have hq : Q a v = b * (eval t d)^2 := by
    simpa only [v, Qmap, eval_C, map_mul, map_pow] using congrArg (eval t) he
  have hw (k : Fin r) : B a (w k) v = 0 := by
    simpa only [v, Bmap, eval_C, map_zero] using congrArg (eval t) (ho k)
  refine ⟨fun i => (eval t d)⁻¹ * v i, ?_, fun k => ?_⟩
  · rw [Qmul, hq, mul_left_comm, ← mul_pow, inv_mul_cancel₀ ht, one_pow, mul_one]
  · rw [Bmul, hw, mul_zero]

end Rational

end Kap15.Subform
