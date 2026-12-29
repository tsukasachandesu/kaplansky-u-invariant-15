import ScaledComplex
import Gamma13
import DifferentialRank

/-! The odd and even complexes with a 4096-dimensional division algebra. -/

namespace Kap15.Hilbert
open Module Index
open scoped TensorProduct Pointwise
variable {F L D : Type} [Field F] [Field L] [Algebra F L] [Ring D] [Algebra F D]
    {n k : ℕ} {a : Fin n → F} {c : F}

section
variable {W : Type} [AddCommGroup W] [Module F W] {g : Fin n → End F W}
variable [FiniteDimensional F W] [FiniteDimensional F D] [Nontrivial D] [NoZeroDivisors D]

set_option maxHeartbeats 900000 in
theorem complex_of_generators13 [NeZero (2 : F)] (ha : ∀ i, a i ≠ 0) (hc : c ≠ 0)
    (hs : ∀ i, g i * g i = algebraMap F (End F W) (c*a i))
    (ht : ∀ i j, i ≠ j → g i * g j + g j * g i = 0)
    (ρ : D →ₐ[F] End F W) (hr : ∀ r i, ρ r * g i = g i * ρ r)
    (hd : finrank F D = 4096) (hw : finrank F W = 4096*k)
    (x : Fin n → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    Nonempty (ComplexData k (Submodule.span F (Set.range x))) := by
  suffices h₀ : Nonempty (ScaledComplex 4096 k (Submodule.span F (Set.range x))) from h₀.elim four_copies
  refine ⟨{ M := L ⊗[F] W
            T := layer W
            d := differential g x
            fg := layer_fg W
            rank := fun U hu => (layer_dim W U hu).trans (by rw [hw])
            action := layer_action W _
            div := ?_
            sub := differential_image hs ht x h
            sup := differential_kernel hc ha hs ht x }⟩
  intro U hu
  rw [← hd]
  exact differential_div ρ hr x U

end

set_option maxHeartbeats 800000 in
theorem complex_matrices13 [NeZero (2 : F)] [Nontrivial D] [NoZeroDivisors D]
    [FiniteDimensional F D] (ha : ∀ i, a i ≠ 0) (hc : c ≠ 0) (hd : finrank F D = 4096)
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
  have hw : finrank F W = 4096*k := by
    simp [W,Module.finrank_pi_fintype,hd,mul_comm]
  exact complex_of_generators13 ha hc hs' ht' ρ hr hd hw x h

variable [NeZero (2 : F)]

set_option maxHeartbeats 700000 in
theorem complex_a13 {a : Fin 13 → F} (ha : ∀ i, a i ≠ 0) (hd : NoZeroDivisors (OddEven (n := 6) a))
    (x : Fin 13 → L) (h : (∑ i, algebraMap F L (a i) * x i^2) = 0) :
    Nonempty (ComplexData 1 (Submodule.span F (Set.range x))) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 6) a ha
  let : Module.Finite F (OddEven (n := 6) a) := fin
  have : Nontrivial (OddEven (n := 6) a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr];decide)
  obtain ⟨c,hc,γ,hs,ht⟩ := gamma_a13 ha
  let G (i) := Matrix.scalar (Fin 1) (γ i)
  apply complex_matrices13 ha hc (show finrank F (OddEven (n := 6) a) = 4096 from hr) G _ _ x h
  · intro i
    unfold G
    rw [← map_mul,hs]
    rfl
  · intro i j hij
    unfold G
    rw [← map_mul,← map_mul,← map_add,ht i j hij,map_zero]

theorem complex_b14 {a : Fin 13 → F} {b : Fin 14 → F} (ha : ∀ i, a i ≠ 0)
    (hd : NoZeroDivisors (OddEven (n := 6) a)) (hb : ∀ i, b i ≠ 0)
    (hf : Frame (A := OddEven (n := 6) a) (Drop13.weights b))
    (x : Fin 14 → L) (h : (∑ i, algebraMap F L (b i) * x i^2) = 0) :
    Nonempty (ComplexData 2 (Submodule.span F (Set.range x))) := by
  obtain ⟨fin,hr,_⟩ := cliffordEven_finrank_and_center (n := 6) a ha
  let : Module.Finite F (OddEven (n := 6) a) := fin
  have : Nontrivial (OddEven (n := 6) a) := Module.nontrivial_of_finrank_pos (R := F)
    (by rw [hr];decide)
  obtain ⟨c,hc,γ,hs,ht⟩ := gamma_b14 hb hf
  exact complex_matrices13 hb hc hr γ hs ht x h

end Kap15.Hilbert
