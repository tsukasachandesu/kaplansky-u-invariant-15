import Drop

/-!
# The criterion for the first fall of the index in the tower

The anticommuting family criterion is an equivalence, before taking any
further extensions. The scalar discriminant condition alone is only necessary.
-/

namespace Kap15.Drop
open Index
open scoped TensorProduct

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R1.H2.R2.H1.lean#L409 (via LTS Wiki)
-- Credit: @bigdegenenergy
lemma sum_sq_of_anticomm {R ι : Type*} [Ring R] (f : ι → R)
    (anti : ∀ i j, i ≠ j → f i * f j = -(f j * f i)) (S : Finset ι) :
    (∑ i ∈ S, f i) * (∑ i ∈ S, f i) = ∑ i ∈ S, f i * f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, mul_add, mul_add, ih]
    have hcross : f i * (∑ j ∈ s, f j) = -((∑ j ∈ s, f j) * f i) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => anti i j fun h => hi (h ▸ hj)
    rw [hcross]
    abel

theorem scalar_frame_sq {I : Type} [Fintype I] {L : Type} [Field L] [Algebra K L]
    (g : I → A) (w : I → K) (h : ∀ i, g i * g i = algebraMap K A (w i))
    (ha : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (t : I → L) :
    let f : A →ₐ[K] L ⊗[K] A := Algebra.TensorProduct.includeRight
    let u := ∑ i, t i • f (g i)
    u * u = algebraMap L (L ⊗[K] A) (∑ i, algebraMap K L (w i) * t i ^ 2) := by
  intro f u
  unfold u
  rw [sum_sq_of_anticomm]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_smul_comm, ← map_mul, h, AlgHom.commutes,
      Algebra.smul_def, sq, mul_comm (algebraMap K L (w i)),
      map_mul (algebraMap L (L ⊗[K] A)) _ (algebraMap K L (w i)),
      ← IsScalarTower.algebraMap_apply K L (L ⊗[K] A)]
  · intro i j hij
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul, ← map_mul,
      ha i j hij, map_neg, smul_neg, mul_comm (t i)]

theorem rad_root {b : Fin 16 → K} (hf : Frame (A := A) (weights b)) :
    ∃ x : Rat14 K ⊗[K] A, x * x = algebraMap (Rat14 K) (Rat14 K ⊗[K] A) (rad b) := by
  obtain ⟨g, hs, ha⟩ := hf
  let t : Fin 15 → Rat14 K := Fin.cons 1
    (fun i => algebraMap (Poly14 K) (Rat14 K) (MvPolynomial.X i))
  have hr : rad b = ∑ i, algebraMap K (Rat14 K) (weights b i) * t i ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [weights, t, Fin.cons_zero, Fin.cons_succ, one_pow, mul_one, rad, map_mul,
      map_neg, map_inv₀, mul_add, Finset.mul_sum, mul_assoc]
  rw [hr]
  exact ⟨_, scalar_frame_sq g (weights b) hs ha t⟩

set_option maxHeartbeats 900000 in
theorem drop_of_frame [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) {b : Fin 16 → K}
    [hn : Fact (∀ r : Rat14 K, r ^ 2 ≠ rad b + 0 * r)]
    (hf : Frame (A := EvenAlg a) (weights b)) :
    ¬ NoZeroDivisors (EvenAlg (fun i => algebraMap K (Quad b) (a i))) := by
  let D := EvenAlg a
  let L := Rat14 K
  let Q := Quad b
  obtain ⟨hfin, hr, _⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite K D := hfin
  let : NoZeroDivisors D := hd
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := K)
    (by change 0 < Module.finrank K (EvenAlg a); rw [hr]; decide)
  let : NoZeroDivisors (L ⊗[K] D) := mvPoly_noZeroDivisors 14 K D
  have : Nontrivial (L ⊗[K] D) := Module.nontrivial_of_finrank_pos (R := L)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  let : IsDomain (L ⊗[K] D) := NoZeroDivisors.to_isDomain _
  let : DivisionRing (L ⊗[K] D) := divisionRingOfFiniteDimensional L (L ⊗[K] D)
  intro bad
  let iso := ((cliffordEvenBaseChange (E := Q) a).trans (reassociate K L Q D)).symm
  have nz : NoZeroDivisors (Q ⊗[L] (L ⊗[K] D)) :=
    Function.Injective.noZeroDivisors iso iso.injective (map_zero _) (map_mul _)
  obtain ⟨x, hx⟩ := rad_root hf
  exact (nosquare_iff_quadratic_tensor (rad b)).mp nz x hx

theorem drop_iff_frame [NeZero (2 : K)] {a : Fin 15 → K} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) {b : Fin 16 → K}
    [hn : Fact (∀ r : Rat14 K, r ^ 2 ≠ rad b + 0 * r)] :
    ¬ NoZeroDivisors (EvenAlg (fun i => algebraMap K (Quad b) (a i))) ↔
      Frame (A := EvenAlg a) (weights b) :=
  ⟨frame_of_drop ha hd, drop_of_frame ha hd⟩

end Kap15.Drop
