import CliffordKernel
import DiagonalStep

/-!
# Finite extension degrees supporting a totally isotropic plane

Two independent, mutually orthogonal isotropic vectors in dimension 15
produce a 4096-dimensional left ideal after scalar extension. Restricting
scalars and acting with the original algebra gives a degree divisible
by four at a division stage and by two at a matrix stage.
-/

namespace Kap15
open Module QuadraticMap Index
open scoped TensorProduct

namespace ResidueIndex

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem partners [Invertible (2 : K)] (q : QuadraticForm K V) (hq : q.Nondegenerate)
    {x y : V} (li : LinearIndependent K ![x,y]) :
    ∃ u v, polar q x u ≠ 0 ∧ polar q y v ≠ 0 ∧ polar q x v = 0 := by
  have hx : x ≠ 0 := li.ne_zero 0
  have hu : ∃ u, polar q x u ≠ 0 := by
    by_contra! h
    exact hx ((nondegenerate_polar_iff.mpr hq).1 x h)
  obtain ⟨u, hu⟩ := hu
  suffices h : ∃ v, polar q x v = 0 ∧ polar q y v ≠ 0 by
    obtain ⟨v, hv, hn⟩ := h
    exact ⟨u, v, hu, hn, hv⟩
  by_contra! bad
  have eq : (-(polar q y u / polar q x u)) • x + (1 : K) • y = 0 := by
    apply (nondegenerate_polar_iff.mpr hq).1
    intro w
    have h := bad (w + (-(polar q x w / polar q x u)) • u) (by
      rw [polar_add_right, polar_smul_right, smul_eq_mul]
      field_simp
      ring)
    rw [polar_add_right, polar_smul_right, smul_eq_mul] at h
    rw [polarBilin_apply_apply, one_smul, polar_add_left, polar_smul_left, smul_eq_mul]
    convert h using 1
    ring
  exact one_ne_zero (LinearIndependent.pair_iff.mp li _ _ eq).2

theorem quarter_ideal [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    {x y : Fin 15 → K} (li : LinearIndependent K ![x,y])
    (hx : (∑ i, a i * x i ^ 2) = 0) (hy : (∑ i, a i * y i ^ 2) = 0)
    (hxy : (∑ i, a i * x i * y i) = 0) :
    ∃ W : Submodule K (EvenAlg a), finrank K W = 4096 ∧ ∀ c, ∀ w ∈ W, c * w ∈ W := by
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  let q := weightedSumSquares K a
  let t : Fin 15 → K := Pi.single 0 1
  have ht : q t ≠ 0 := by
    simp [q, t, weightedSumSquares_apply, smul_eq_mul, Pi.single_apply, ha 0]
  have hx' : q x = 0 := by simpa only [q, weightedSumSquares_apply, smul_eq_mul, pow_two] using hx
  have hy' : q y = 0 := by simpa only [q, weightedSumSquares_apply, smul_eq_mul, pow_two] using hy
  have hxy' : polar q x y = 0 := by
    unfold q
    rw [show (0 : K) = 2 * ∑ i, a i * x i * y i by rw [hxy, mul_zero]]
    simp only [QuadraticMap.polar, weightedSumSquares_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    ring
  obtain ⟨u,v,hu,hv,hxv⟩ := partners q (diagonal_nondegenerate a ha) li
  obtain ⟨fin, hr, _⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite K (CliffordAlgebra.even q) := fin
  obtain ⟨W, hw, hs⟩ := CliffordKernel.quarter q t x y ht hx' hy' hxy' u v hu hv hxv
  change finrank K (CliffordAlgebra.even q) = 4 ^ 7 at hr
  rw [hr] at hw
  have hW : finrank K W = 4096 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (hw.trans (by decide : 4 ^ 7 = 4 * 4096))
  exact ⟨W, hW, hs⟩

theorem rank_of_rep [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    (hi : LargeIndex a) [FiniteDimensional K V] (j : EvenAlg a →ₐ[K] End K V) :
    8192 ∣ finrank K V ∧ (NoZeroDivisors (EvenAlg a) → 16384 ∣ finrank K V) := by
  obtain ⟨fin, hr, _⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite K (EvenAlg a) := fin
  have : Nontrivial (EvenAlg a) := Module.nontrivial_of_finrank_pos (R := K)
    (by rw [hr]; decide)
  have hd (h : NoZeroDivisors (EvenAlg a)) : 16384 ∣ finrank K V := by
    have hdiv := ActionRank.division j
    rw [hr] at hdiv
    exact hdiv
  refine ⟨?_, hd⟩
  rcases hi with h | ⟨D, ir, nt, ia, fd, nz, hD, ⟨e⟩⟩
  · exact dvd_trans (by decide : 8192 ∣ 16384) (hd h)
  · have hM := ActionRank.matrix (j.comp e.symm.toAlgHom)
    rw [hD] at hM
    exact hM

end ResidueIndex

set_option maxHeartbeats 1000000 in
theorem plane_degree {K E : Type} [Field K] [NeZero (2 : K)] [Field E] [Algebra K E]
    [FiniteDimensional K E] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    {x y : Fin 15 → E} (li : LinearIndependent E ![x,y])
    (hx : (∑ i, algebraMap K E (a i) * x i ^ 2) = 0)
    (hy : (∑ i, algebraMap K E (a i) * y i ^ 2) = 0)
    (hxy : (∑ i, algebraMap K E (a i) * x i * y i) = 0) :
    2 ∣ finrank K E ∧ (NoZeroDivisors (EvenAlg a) → 4 ∣ finrank K E) := by
  have : NeZero (2 : E) := NeZero.nat_of_injective (n := 2) (algebraMap K E).injective
  let b := fun i => algebraMap K E (a i)
  have hb : ∀ i, b i ≠ 0 := fun i =>
    (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr (ha i)
  let C := EvenAlg b
  obtain ⟨fin, _, _⟩ := cliffordEven_finrank_and_center (n := 7) b hb
  let : Module.Finite E C := fin
  let : Algebra K C := Algebra.compHom C (algebraMap K E)
  let : IsScalarTower K E C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : EvenAlg a →ₐ[K] C :=
    ((cliffordEvenBaseChange (E := E) a).symm.toAlgHom.restrictScalars K).comp
      Algebra.TensorProduct.includeRight
  obtain ⟨W, hw, hs⟩ := ResidueIndex.quarter_ideal hb li hx hy hxy
  let W' := W.restrictScalars K
  let ρ := ActionRank.restrict ((Algebra.lmul K C).comp j) W'
    (fun d z hz => hs (j d) z hz)
  have : Module.Finite K C := Module.Finite.trans E C
  have hd : finrank K W' = finrank K E * 4096 := by
    change finrank K W = _
    rw [← Module.finrank_mul_finrank K E W, hw]
  obtain ⟨h₂,h₄⟩ := ResidueIndex.rank_of_rep ha hi ρ
  rw [hd] at h₂ h₄
  constructor
  · omega
  · intro h
    specialize h₄ h
    omega

end Kap15
