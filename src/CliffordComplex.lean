import DifferentialRank
import Gamma

/-!
# The two complexes of ranks one and two over the even algebra

Right multiplication on rows commutes with the left action of D.
For the odd form one copy of D suffices, while for the even form
we take two copies and the off-diagonal matrices from the frame.
-/

namespace Kap15.Hilbert
open Module Index
variable {F L D : Type} [Field F] [Field L] [Algebra F L] [Ring D] [Algebra F D]
    {n k : ℕ} {a : Fin n → F} {c : F}

set_option maxHeartbeats 800000 in
theorem complex_matrices [NeZero (2 : F)] [Nontrivial D] [NoZeroDivisors D]
    [FiniteDimensional F D] (ha : ∀ i, a i ≠ 0) (hc : c ≠ 0) (hd : finrank F D = 16384)
    (γ : Fin n → Matrix (Fin k) (Fin k) D)
    (hs : ∀ i, γ i * γ i = algebraMap F (Matrix (Fin k) (Fin k) D) (c*a i))
    (ht : ∀ i j, i ≠ j → γ i * γ j + γ j * γ i = 0)
    (x : Fin n → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    Nonempty (ComplexData k (Submodule.span F (Set.range x))) := by
  let W := Fin k → D
  let g (i) : End F W := (γ i).vecMulLinear.restrictScalars F
  let ρ : D →ₐ[F] End F W := Algebra.lsmul F F W
  have hs' (i) : g i * g i = algebraMap F (End F W) (c*a i) := by
    apply LinearMap.ext
    intro v
    change Matrix.vecMul (Matrix.vecMul v (γ i)) (γ i) = (c*a i) • v
    rw [Matrix.vecMul_vecMul, hs, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul,
      Matrix.vecMul_one]
  have ht' (i j) (hij : i ≠ j) : g i*g j + g j*g i = 0 := by
    apply LinearMap.ext
    intro v
    change Matrix.vecMul (Matrix.vecMul v (γ j)) (γ i) +
      Matrix.vecMul (Matrix.vecMul v (γ i)) (γ j) = 0
    rw [Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,add_comm,← Matrix.vecMul_add,
      ht i j hij,Matrix.vecMul_zero]
  have hr (r i) : ρ r * g i = g i * ρ r := by
    apply LinearMap.ext
    intro v
    exact (Matrix.smul_vecMul r v (γ i)).symm
  have hw : finrank F W = 16384*k := by
    simp [W,Module.finrank_pi_fintype,hd,mul_comm]
  exact complex_of_generators ha hc hs' ht' ρ hr hd hw x h

variable [NeZero (2 : F)]

theorem complex_a {a : Fin 15 → F} (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (EvenAlg a))
    (x : Fin 15 → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    Nonempty (ComplexData 1 (Submodule.span F (Set.range x))) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite F (EvenAlg a) := fin
  have : Nontrivial (EvenAlg a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr];decide)
  obtain ⟨c,hc,γ,hs,ht⟩ := gamma_a ha
  let G (i) := Matrix.scalar (Fin 1) (γ i)
  apply complex_matrices ha hc (show finrank F (EvenAlg a) = 16384 from hr) G _ _ x h
  · intro i
    unfold G
    rw [← map_mul,hs]
    rfl
  · intro i j hij
    unfold G
    rw [← map_mul,← map_mul,← map_add,ht i j hij,map_zero]

theorem complex_b {a : Fin 15 → F} {b : Fin 16 → F} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (EvenAlg a)) (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := EvenAlg a) (Drop.weights b))
    (x : Fin 16 → L) (h : (∑ i, algebraMap F L (b i) * x i^2) = 0) :
    Nonempty (ComplexData 2 (Submodule.span F (Set.range x))) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 7) a ha
  let : Module.Finite F (EvenAlg a) := fin
  have : Nontrivial (EvenAlg a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr];decide)
  obtain ⟨c,hc,γ,hs,ht⟩ := gamma_b hb hf
  exact complex_matrices hb hc hr γ hs ht x h

end Kap15.Hilbert
