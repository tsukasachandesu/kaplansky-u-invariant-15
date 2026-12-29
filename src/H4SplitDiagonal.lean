import H4PointFrame
import H4Realization
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A finite field of definition for the split chart of the given diagonal
form. Only the square roots of the weights and of -1 are needed. -/
noncomputable section
open Kap15 QuadraticMap
namespace H4.Orthogonal.BigCell
set_option maxHeartbeats 700000

variable {k : Type} [Field k] {m : ℕ}

private theorem norm_flatten (v : Ambient m k) :
    Diag (fun _ : Fin (size m) => (1 : k)) (flatten m k v) =
    (∑ i, v.1 i ^ 2) + (∑ i, v.2.1 i ^ 2) + dot v.2.2 v.2.2 := by
  let e : (Row m ⊕ (Row m ⊕ Fin 3)) ≃ Fin (size m) :=
    (Equiv.sumCongr (Equiv.refl (Row m)) finSumFinEquiv).trans finSumFinEquiv
  have he (i) : flatten m k v (e i) = blocks m k v i := by
    change blocks m k v (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
  simp only [Diag,weightedSumSquares_apply,smul_eq_mul,one_mul,← _root_.sq]
  rw [← Equiv.sum_comp e]
  simp only [he,Fintype.sum_sum_type,dot,_root_.sq,add_assoc]
  rfl

variable [CharZero k]

private def mix (m : ℕ) (u : k) (hu : u^2 = -1) : Ambient m k ≃ₗ[k] Ambient m k where
  toFun v := (fun i => (v.1 i + v.2.1 i)/2,fun i => u * (v.1 i - v.2.1 i)/2,v.2.2)
  invFun v := (fun i => v.1 i - u * v.2.1 i,fun i => v.1 i + u * v.2.1 i,v.2.2)
  left_inv v := by
    ext i
    · dsimp; linear_combination -(v.1 i - v.2.1 i)/2 * hu
    · dsimp; linear_combination (v.1 i - v.2.1 i)/2 * hu
    · rfl
  right_inv v := by
    ext i
    · dsimp; ring
    · dsimp; linear_combination -v.2.1 i * hu
    · rfl
  map_add' v w := by ext i <;> simp <;> ring
  map_smul' c v := by ext i <;> simp <;> ring

theorem frame_of_roots (a : Fin (size m) → k) (ha : ∀ i, a i ≠ 0)
    (r : Fin (size m) → k) (hr : ∀ i, r i ^ 2 = a i)
    (u : k) (hu : u ^ 2 = -1) : Nonempty (Frame (Diag a) m) := by
  let c (i) := Units.mk0 (r i) (show r i ≠ 0 from fun h => ha i (by rw [← hr,h]; simp))
  let E : (Diag a).IsometryEquiv (Diag (fun _ => (1 : k))) :=
    QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares c
      (fun i => by change 1 * r i ^ 2 = _; rw [one_mul,hr])
  refine ⟨⟨((mix m u hu).trans (flatten m k)).trans E.symm.toLinearEquiv,?_⟩⟩
  intro v
  refine (E.symm.map_app _).trans ?_
  change Diag _ (flatten m k (mix m u hu v)) = _
  rw [norm_flatten,← Finset.sum_add_distrib]
  unfold form
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ((v.1 i + v.2.1 i) / 2)^2 + (u * (v.1 i - v.2.1 i) / 2)^2 = _
  rw [div_pow,div_pow,mul_pow,hu]
  ring

omit [CharZero k] in
theorem finite_roots {ι : Type} [Finite ι] (a : ι → k) :
    ∃ L : IntermediateField k (AlgebraicClosure k), FiniteDimensional k L ∧
      ∃ r : ι → L, ∀ i, r i ^ 2 = algebraMap k L (a i) := by
  let A := AlgebraicClosure k
  choose r hr using fun i => IsAlgClosed.exists_eq_mul_self (algebraMap k A (a i))
  let L := IntermediateField.adjoin k (Set.range r)
  let : Finite (Set.range r) := (Set.finite_range r).to_subtype
  refine ⟨L,IntermediateField.finiteDimensional_adjoin (fun x _ =>
    Algebra.IsIntegral.isIntegral x), fun i => ⟨r i,IntermediateField.subset_adjoin k _
      (Set.mem_range_self i)⟩,?_⟩
  intro i
  apply Subtype.ext
  rw [_root_.sq]
  exact (hr i).symm

omit [CharZero k] in
theorem extend_diag {K : Type} [Field K] (i : k →+* K) {n : ℕ} (a z : Fin n → k) :
    Diag (i ∘ a) (i ∘ z) = i (Diag a z) := by
  simp only [Diag,weightedSumSquares_apply,smul_eq_mul,Function.comp_apply,map_sum,map_mul]

/-- A single finite extension suffices for every residue field over it. -/
theorem finite_aim (a z : Fin 15 → k) (ha : ∀ i, a i ≠ 0)
    (hne : z ≠ 0) (hz : Diag a z = 0) :
    ∃ L : IntermediateField k (AlgebraicClosure k), FiniteDimensional k L ∧
      ∃ u : L, u ^ 2 = -1 ∧ ∀ {K : Type} [Field K] (i : L →+* K),
        let ρ := i.comp (algebraMap k L)
        ∃ e : Frame (Diag (ρ ∘ a)) 5, direction e = ρ ∘ z := by
  obtain ⟨L,hL,r,hr⟩ := finite_roots (Option.elim · (-1 : k) a)
  refine ⟨L,hL,r none,by rw [hr]; simp,?_⟩
  intro K inst i ρ
  have : CharZero K := ⟨fun x y h =>
    Nat.cast_injective (R:=k) (ρ.injective (by simpa only [map_natCast] using h))⟩
  have ha' (j) : (ρ ∘ a) j ≠ 0 := fun h =>
    ha j (ρ.injective (h.trans (map_zero ρ).symm))
  obtain ⟨e⟩ := frame_of_roots (m:=5) (ρ ∘ a) ha' (fun j => i (r (some j)))
    (fun j => by rw [← map_pow,hr]; rfl) (i (r none))
    (by rw [← map_pow,hr]; simp)
  apply e.aim (diagonal_nondegenerate _ ha')
  · intro h
    apply hne
    funext j
    exact ρ.injective (by rw [Pi.zero_apply,map_zero]; exact congrFun h j)
  · rw [extend_diag,hz,map_zero]

#print axioms finite_aim
#print axioms frame_of_roots
#print axioms finite_roots
end H4.Orthogonal.BigCell
end
