import BPlane

/-! A paired Clifford representation in an algebra without zero divisors
forces anisotropy. This eliminates a redundant isotropic first chart,
even when arbitrary later charts are permitted. -/
namespace Kap15.Hilbert
open QuadraticMap Module
variable {F D V : Type} [Field F] [Ring D] [Algebra F D] [Nontrivial D] [NoZeroDivisors D]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem paired_anisotropic [Invertible (2 : F)] {q : QuadraticForm F V}
    (hn : q.Nondegenerate) (hd : 4 < finrank F V) {c : F} (hc : c ≠ 0)
    {P Q : V →ₗ[F] D}
    (hp : ∀ x, P x * Q x = algebraMap F D (c*q x))
    (hq : ∀ x, Q x * P x = algebraMap F D (c*q x)) {x : V} (hx : q x = 0) : x = 0 := by
  apply (nondegenerate_polar_iff.mpr hn).1
  intro y
  change polar q x y = 0
  obtain ⟨z,hz,hzx,hzy⟩ := anisotropic_orthogonal q hn hd x y
  have h0 : P x * Q z = 0 := by
    rcases mul_eq_zero.mp (pair_nil hp hq hzx hx) with h | h <;> exact h
  have h1 := pair_anti hp hq hzx hzy
  rw [h0,zero_mul,mul_zero,zero_add] at h1
  by_contra he
  exact (map_ne_zero (algebraMap F D)).mpr
    (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc he)) (mul_ne_zero hc hz)) h1.symm

theorem frame_anisotropic [NeZero (2 : F)] {b : Fin 16 → F} (hb : ∀ i, b i ≠ 0)
    (hf : Index.Frame (A := D) (Drop.weights b)) : Aniso b := by
  let : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨c,hc,P,Q,hs,ht,hp,hq⟩ := gamma_pair hb hf
  intro x hx
  apply paired_anisotropic (diagonal_nondegenerate b hb)
    (by rw [Module.finrank_pi,Fintype.card_fin]; decide) hc (paired_norm hs hp) (paired_norm ht hq)
  simpa only [weightedSumSquares_apply,smul_eq_mul,pow_two] using hx

end Kap15.Hilbert
