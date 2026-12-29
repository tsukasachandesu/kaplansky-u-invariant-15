import Translate
import ResidueIndex
import OddPrime

/-!
# Degrees of polynomial paths through an exceptional divisor

An irreducible divisor supporting a totally isotropic plane has even
degree along every polynomial path translated by independent variables.
Before any drop in the even Clifford index this degree is divisible by four.
-/

namespace Kap15
open Index
open scoped TensorProduct
variable {F : Type} [Field F] [NeZero (2 : F)] {a : Fin 15 → F}

theorem division_rat (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (EvenAlg a)) :
    NoZeroDivisors (EvenAlg (fun i => algebraMap F (Rat14 F) (a i))) := by
  obtain ⟨fin, hr, _⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite F (EvenAlg a) := fin
  have : Nontrivial (EvenAlg a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr]; decide)
  let : NoZeroDivisors (Rat14 F ⊗[F] EvenAlg a) := mvPoly_noZeroDivisors 14 F (EvenAlg a)
  let e := cliffordEvenBaseChange (E := Rat14 F) a
  exact Function.Injective.noZeroDivisors e e.injective (map_zero _) (map_mul _)

-- Scalar extension of the matrix case, following the tensor calculation by @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.karpenko.R3.H3.R1.H2.lean (via LTS Wiki)
theorem index_rat (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a) :
    LargeIndex (fun i => algebraMap F (Rat14 F) (a i)) := by
  rcases hi with hd | ⟨D, ir, nt, ia, fd, nz, hD, ⟨e⟩⟩
  · exact Or.inl (division_rat ha hd)
  right
  let K := Rat14 F
  let : NoZeroDivisors (K ⊗[F] D) := mvPoly_noZeroDivisors 14 F D
  have hdim : Module.finrank K (K ⊗[F] D) = 4096 := by rw [Module.finrank_baseChange, hD]
  have : Nontrivial (K ⊗[F] D) := Module.nontrivial_of_finrank_pos (R := K)
    (by rw [hdim]; decide)
  let r := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[F] K) e).toRingEquiv
  let g : K ⊗[F] EvenAlg a ≃ₐ[K] K ⊗[F] Matrix (Fin 2) (Fin 2) D :=
    { r with
      commutes' := fun k => by
        change Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[F] K) e (k ⊗ₜ[F] 1) =
          k ⊗ₜ[F] (1 : Matrix (Fin 2) (Fin 2) D)
        simp }
  refine ⟨K ⊗[F] D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hdim, ⟨?_⟩⟩
  exact (cliffordEvenBaseChange (E := K) a).trans (g.trans (matrixTensorEquiv F K D))

namespace Subform
open Polynomial Translate

set_option maxHeartbeats 1000000 in
theorem ReducedPlane.path_degree (ha : ∀ i, a i ≠ 0) (hi : LargeIndex a)
    {p : Poly14 F} (hp : Prime p)
    (plane : ReducedPlane p (fun i => MvPolynomial.C (a i))) (h : Fin 14 → F[X]) :
    2 ∣ (path h p).natDegree ∧
    (NoZeroDivisors (EvenAlg a) → 4 ∣ (path h p).natDegree) := by
  by_cases hd : (path h p).natDegree = 0
  · simp [hd]
  let K := Rat14 F
  have : NeZero (2 : K) := NeZero.nat_of_injective (n := 2) (algebraMap F K).injective
  obtain ⟨E, ie, ia, fd, j, hdim, hj, hC⟩ := field_of_prime (path_prime h hp) hd
  have hk (z : Poly14 F) : (j.comp (path h)) z = 0 ↔ p ∣ z := by
    rw [RingHom.comp_apply, hj, path_dvd_iff]
  obtain ⟨x,y,li,hx,hy,hxy⟩ := plane.at_field (j.comp (path h)) hk
  have hc (z : F) : (j.comp (path h)) (MvPolynomial.C z) =
      algebraMap K E (algebraMap F K z) := by
    rw [RingHom.comp_apply, path_C, hC]; rfl
  simp only [Q, B, hc] at hx hy hxy
  have hn : ∀ i, algebraMap F K (a i) ≠ 0 :=
    fun i => (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr (ha i)
  obtain ⟨h2, h4⟩ := plane_degree hn (index_rat ha hi) li hx hy hxy
  rw [← hdim]
  exact ⟨h2, fun hD => h4 (division_rat ha hD)⟩

end Subform
end Kap15
