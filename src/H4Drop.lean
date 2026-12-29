import H4Brauer
import H4D
import Component

/-! A drop for a diagonal chart. The Clifford action comes from the descended
square root, and the column action from the actual quadratic tensor splitting. -/
noncomputable section
namespace Kap15.H4Index
open CliffordAlgebra QuadraticMap Module Index H4.IndexReduction
open PfTenKNEvenCliffordBaseChange
open scoped TensorProduct

variable {K : Type} [Field K] {m i : ℕ}

/-- The root coordinate comes first, then the unit coordinate and the variables. -/
def order (m : ℕ) : Fin (m+3) ≃ Fin (m+3) := by
  let f : Fin (m+3) → Fin (m+3) := Fin.cons (Fin.castSucc (Fin.last (m+1)))
    (Fin.cons (Fin.last (m+2)) (fun i : Fin (m+1) => i.castSucc.castSucc))
  refine Equiv.ofBijective f (Finite.surjective_iff_bijective.mp ?_)
  intro t
  cases t using Fin.lastCases with
  | last => exact ⟨(0 : Fin (m+2)).succ, by simp [f]⟩
  | cast j =>
    cases j using Fin.lastCases with
    | last => exact ⟨0, by simp [f]⟩
    | cast j => exact ⟨j.succ.succ, by simp [f]⟩

def weights (b : Fin (m+3) → K) : Fin (m+2) → K :=
  fun j => -(b (order m 0))⁻¹ * b (order m j.succ)

/-- The source is the original diagonal form, before permuting its coordinates. -/
def fromFrame [Invertible (2 : K)] {D : Type} [Ring D] [Algebra K D]
    (b : Fin (m+3) → K) (hb : ∀ j, b j ≠ 0)
    (g : Fin (m+2) → D) (hs : ∀ j, g j * g j = algebraMap K D (weights b j))
    (ht : ∀ j k, j ≠ k → g j * g k = -(g k * g j)) :
    even (Diag b) →ₐ[K] D := by
  let c := b ∘ order m
  let e : (Diag b).IsometryEquiv (Diag c) :=
    ⟨LinearEquiv.funCongrLeft K K (order m), fun x => by
      simp only [Diag, weightedSumSquares_apply]
      exact (order m).sum_comp (fun j => b j • (x j * x j))⟩
  let u := neg_ne_zero.mpr (inv_ne_zero (hb (order m 0)))
  let l := removeLine u (diagonalIsometry c (hb _))
  let f : CliffordAlgebra (Diag (weights b)) →ₐ[K] D :=
    CliffordAlgebra.lift _ ⟨Nine.letters g, Nine.letters_square hs ht⟩
  exact f.comp ((evenEquivOfIsometry e).trans l).toAlgHom

variable {A : Type} [Ring A] [Algebra K A]

abbrev StaysDivision (K L : Type) [Field K] [Field L] [Algebra K L]
    (A : Type) [Ring A] [Algebra K A] := NoZeroDivisors (L ⊗[K] A)

def Halves (K L : Type) [Field K] [Field L] [Algebra K L]
    (A : Type) [Ring A] [Algebra K A] (i : ℕ) : Prop :=
  ∃ (B : Type) (_ : Ring B) (_ : Nontrivial B) (_ : Algebra L B)
    (_ : Module.Finite L B) (_ : NoZeroDivisors B),
    finrank L B = 4^(i-1) ∧ Nonempty ((L ⊗[K] A) ≃ₐ[L] TwoMat B)

-- The square-root descent is Index.mvPoly_pencil_induction (@bigdegenenergy).
-- The normalization follows Kap15.Drop13.frame_of_drop, now for every m.
set_option maxHeartbeats 1200000 in
theorem frame [Nontrivial A] [Module.Finite K A] [NoZeroDivisors A]
    (b : Fin (m+3) → K) [Fact (∀ t : ChartFrac K m, t^2 ≠ radicand b + 0*t)]
    (loss : ¬ StaysDivision K (Chart b) A) :
    Frame (A := A) (weights b) := by
  let T := ChartFrac K m
  let d := b (Fin.castSucc (Fin.last (m+1)))
  let e := -d⁻¹ * b (Fin.last (m+2))
  let c := fun j : Fin (m+1) => -d⁻¹ * b j.castSucc.castSucc
  have hw : weights b = Fin.cons e c := by
    funext j
    cases j using Fin.cases <;> simp [weights, order, e, c, d]
  have hδ : radicand b = algebraMap K T e + ∑ j : Fin (m+1),
      algebraMap K T (c j) * (algebraMap (ChartPoly K m) T (MvPolynomial.X j)) ^ 2 := by
    dsimp [radicand,e,c,d,T]
    rw [mul_add,Finset.mul_sum,map_mul,map_neg,map_inv₀]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,map_neg,map_inv₀,mul_assoc]
  obtain ⟨hd,desc⟩ := mvPoly_pencil_induction (m+1) K A e c
  have : Nontrivial (T ⊗[K] A) := Module.nontrivial_of_finrank_pos (R := T)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  let : IsDomain (T ⊗[K] A) := NoZeroDivisors.to_isDomain _
  let : DivisionRing (T ⊗[K] A) := divisionRingOfFiniteDimensional T _
  rw [hw]
  by_contra hn
  apply loss
  let L := Chart b
  have hno : ∀ x : T ⊗[K] A, x * x ≠ algebraMap T (T ⊗[K] A) (radicand b) := by
    intro x hx
    rw [hδ] at hx
    exact hn (desc x hx)
  have : NoZeroDivisors (L ⊗[T] (T ⊗[K] A)) :=
    (nosquare_iff_quadratic_tensor _).mpr hno
  let e' := reassociate K T L A
  exact Function.Injective.noZeroDivisors e' e'.injective (map_zero _) (map_mul _)

-- Column action as in KaplanskyNineCliffordIndex.finrank_dvd_of_matrix_representation.
open scoped Matrix.Module in
def columns {T L D B : Type} [Field T] [CharZero T] [Field L] [Algebra T L]
    [Module.Finite T L] [DivisionRing D] [Algebra T D] [Module.Finite T D]
    [Ring B] [Algebra L B] [Module.Finite L B] [Invertible (2 : T)] {d : ℕ}
    (hL : finrank T L ≤ 2) (hi : 1 ≤ i) (hd : finrank T D = 4^i)
    (hB : finrank L B = 4^(i-1)) (e : (L ⊗[T] D) ≃ₐ[L] TwoMat B)
    (b : Fin d → T) (hb : ∀ j, b j ≠ 0) (φ : even (Diag b) →ₐ[T] D) :
    Drop d i (i-1) := by
  let inc : D →ₐ[T] L ⊗[T] D := Algebra.TensorProduct.includeRight
  let f : D →+* TwoMat B := e.toRingEquiv.toRingHom.comp inc.toRingHom
  let W := Fin 2 → B
  letI : Module T W := Module.compHom W (algebraMap T L)
  haveI : IsScalarTower T L W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module D W := Module.compHom W f
  haveI : IsScalarTower T D W := IsScalarTower.of_algebraMap_smul fun a v => by
    change e (inc (algebraMap T D a)) • v = algebraMap T L a • v
    rw [inc.commutes, IsScalarTower.algebraMap_apply T L (L ⊗[T] D), e.commutes]
    change Matrix.scalar (Fin 2) (algebraMap L B (algebraMap T L a)) • v = _
    rw [Matrix.Module.scalar_smul]
    ext j
    exact (Algebra.smul_def _ (v j)).symm
  refine ⟨T,L,hL,D,by rw [hd,pow_mul]; rfl,Diag b,
    (nondegenerate_associated_iff.mpr (diagonal_nondegenerate b hb)).1,φ,W,?_⟩
  rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    hB,show (4 : ℕ) = 2^2 by decide,←pow_mul,←pow_succ']
  congr 1
  omega

set_option maxHeartbeats 1600000 in
/-- Dichotomy for the division factor itself. In the matrix case we construct
the reduction witness from the very same scalar extension and matrix isomorphism. -/
theorem divisionStep [CharZero K] [Nontrivial A] [Module.Finite K A] [NoZeroDivisors A]
    (b : Fin (m+3) → K) (hb : ∀ j, b j ≠ 0)
    [hn : Fact (∀ t : ChartFrac K m, t^2 ≠ radicand b + 0*t)]
    (hc : ScalarCenter (ChartFrac K m) (ChartFrac K m ⊗[K] A))
    (hd : finrank K A = 4^i) :
    StaysDivision K (Chart b) A ∨
    (1 ≤ i ∧ Nonempty (Drop (m+3) i (i-1)) ∧
      Halves K (Chart b) A i) := by
  by_cases h : StaysDivision K (Chart b) A
  · exact .inl h
  right
  have hi : 1 ≤ i := by
    by_contra! h0
    exact h (large_chart_domain hd b hb (by omega))
  let T := ChartFrac K m
  let L := Chart b
  let D := T ⊗[K] A
  have hD : finrank T D = 4^i := by rw [Module.finrank_baseChange,hd]
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := T) (by rw [hD]; positivity)
  have : NoZeroDivisors D := mvPoly_noZeroDivisors (m+1) K A
  have : CharZero T := (RingHom.charZero_iff (algebraMap K T).injective).mp inferInstance
  let iso := reassociate K T L A
  rcases quad_tensor_div_or_m2 (L := T) (B := D) hi hD hc (radicand b) hn.out with
    hdiv | ⟨B,_,_,_,_,_,hB,⟨e⟩⟩
  · exact (h (Function.Injective.noZeroDivisors iso iso.injective (map_zero _) (map_mul _))).elim
  refine ⟨hi,?_,B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hB,
    ⟨iso.trans e⟩⟩
  obtain ⟨g,hs,ht⟩ := frame b h
  let : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero)
  let : Invertible (2 : T) := invertibleOfNonzero (two_ne_zero)
  let : IsDomain D := NoZeroDivisors.to_isDomain _
  let : DivisionRing D := divisionRingOfFiniteDimensional T D
  let v := fromFrame b hb g hs ht
  let u : (T ⊗[K] even (Diag b)) →ₐ[T] D :=
    Algebra.TensorProduct.map (AlgHom.id T T) v
  let φ := u.comp (cliffordEvenBaseChange (E := T) b).toAlgHom
  exact ⟨columns (L := L) (D := D) (B := B) (QuadraticAlgebra.finrank_eq_two _ _).le
    hi hD hB e (fun j => algebraMap K T (b j))
      (fun j => (map_ne_zero _).mpr (hb j)) φ⟩

#print axioms divisionStep
end Kap15.H4Index
end
