import ActionRank
import Corner

/-!
# The minimum dimension of a nontrivial Clifford action

The induction uses the matrix units from ActionRank.matrix. It applies
also after passage to a second quadratic extension, when the coindex
can reach four.
-/
namespace Kap15.Mixed
open Module ActionRank
variable {K D V : Type} [Field K] [Ring D] [Algebra K D] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Nontrivial V] {h : ℕ}

theorem matrix_half (ρ : TwoMat D →ₐ[K] End K V) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module K U) (_ : FiniteDimensional K U)
      (_ : Nontrivial U) (_ : D →ₐ[K] End K U), 2 * finrank K U = finrank K V := by
  let u : Matrix (Fin 2) (Fin 2) D := Matrix.single 0 1 1
  let v : Matrix (Fin 2) (Fin 2) D := Matrix.single 1 0 1
  have sq : u * u = 0 := Matrix.single_mul_single_of_ne 1 0 1 0 (by decide) 1
  have mix : u * v + v * u = 1 := by
    unfold u v
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hu (x : V) : ρ u (ρ u x) = 0 := by
    rw [← Module.End.mul_apply, ← map_mul, sq, map_zero]; rfl
  have hv (x : V) : ρ u (ρ v x) + ρ v (ρ u x) = x := by
    change (ρ u * ρ v + ρ v * ρ u) x = x
    rw [← map_mul, ← map_mul, ← map_add, mix, map_one]; rfl
  let f : D →ₐ[K] Matrix (Fin 2) (Fin 2) D := Matrix.scalarAlgHom (Fin 2) K
  have commute (d : D) : u * f d = f d * u := by
    ext i j
    change (u * Matrix.diagonal (fun _ : Fin 2 => d)) i j = (Matrix.diagonal (fun _ : Fin 2 => d) * u) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [u, Matrix.single_apply]
    <;> split <;> simp
  have stable (d : D) (x : V) (hx : x ∈ LinearMap.ker (ρ u)) :
      (ρ.comp f) d x ∈ LinearMap.ker (ρ u) := by
    change ρ u (ρ (f d) x) = 0
    rw [← Module.End.mul_apply, ← map_mul, commute, map_mul, Module.End.mul_apply,
      LinearMap.mem_ker.mp hx, map_zero]
  have hd := half (ρ u) (ρ v) hu hv
  have ht : 0 < finrank K V := Module.finrank_pos
  have hn : Nontrivial (LinearMap.ker (ρ u)) :=
    Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  exact ⟨_,inferInstance,inferInstance,inferInstance,hn,ActionRank.restrict (ρ.comp f) _ stable,hd⟩

theorem min_dimension (hi : IndexBound K h D) (ρ : D →ₐ[K] End K V) :
    4^h * finrank K D ≤ (finrank K V)^2 := by
  induction hi generalizing V with
  | @division A _ _ _ _ _ r hr dim =>
    have hd := Nat.le_of_dvd (Module.finrank_pos (R:=K) (M:=V)) (ActionRank.division ρ)
    have hn : 4^h ≤ finrank K A := by rw [dim]; exact Nat.pow_le_pow_right (by decide) hr
    rw [sq]
    exact Nat.mul_le_mul (hn.trans hd) hd
  | matrix hi ih =>
    have := hi.finite
    obtain ⟨U,_,_,_,_,τ,hd⟩ := matrix_half ρ
    have hm := ih τ
    rw [Module.finrank_matrix,Fintype.card_fin,←hd]
    nlinarith only [hm]
  | equiv e _ ih =>
    rw [e.toLinearEquiv.finrank_eq]
    exact ih (ρ.comp e.symm.toAlgHom)

end Kap15.Mixed
#print axioms Kap15.Mixed.min_dimension
