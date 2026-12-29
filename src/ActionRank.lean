import IndexTower

/-!
# Ranks of representations of a division algebra and of its double

A square-zero operator with a contracting partner has a kernel of exactly
half the dimension. This applies to matrix units and to Clifford generators.
-/

namespace Kap15.ActionRank
open Module

variable {K D V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem half [FiniteDimensional K V] (u v : End K V)
    (hu : ∀ x, u (u x) = 0) (hv : ∀ x, u (v x) + v (u x) = x) :
    2 * finrank K (LinearMap.ker u) = finrank K V := by
  have eq : LinearMap.range u = LinearMap.ker u := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact hu y
    · intro hx
      exact ⟨v x, by simpa only [LinearMap.mem_ker.mp hx, map_zero, add_zero] using hv x⟩
  have h := LinearMap.finrank_range_add_finrank_ker u
  rwa [eq, ← two_mul] at h

variable [Ring D] [Algebra K D]

def restrict (ρ : D →ₐ[K] End K V) (W : Submodule K V)
    (hw : ∀ d, ∀ x ∈ W, ρ d x ∈ W) : D →ₐ[K] End K W where
  toFun d := (ρ d).restrict (hw d)
  map_zero' := by ext x; change ρ 0 x = 0; rw [map_zero]; rfl
  map_one' := by ext x; change ρ 1 x = x; rw [map_one]; rfl
  map_add' a b := by
    ext x
    change ρ (a + b) x = ρ a x + ρ b x
    rw [map_add]; rfl
  map_mul' a b := by
    ext x
    change ρ (a * b) x = ρ a (ρ b x)
    rw [map_mul]; rfl
  commutes' a := by
    ext x
    change ρ (algebraMap K D a) x = a • (x : V)
    rw [ρ.commutes]; rfl

-- The use of the tower law for a representation is adapted from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/proofs/KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H3.lean#L61-L77 (via LTS Wiki)
theorem division [Module.Finite K D] [Nontrivial D] [NoZeroDivisors D]
    (ρ : D →ₐ[K] End K V) : finrank K D ∣ finrank K V := by
  let : IsDomain D := NoZeroDivisors.to_isDomain D
  let : DivisionRing D := divisionRingOfFiniteDimensional K D
  let : Module D V := Module.compHom V ρ.toRingHom
  let : IsScalarTower K D V := IsScalarTower.of_algebraMap_smul fun a x => by
    change ρ (algebraMap K D a) x = a • x
    rw [ρ.commutes]; rfl
  exact Module.finrank_dvd_finrank_right K D V

theorem matrix [Module.Finite K D] [Nontrivial D] [NoZeroDivisors D]
    [FiniteDimensional K V] (ρ : Matrix (Fin 2) (Fin 2) D →ₐ[K] End K V) :
    2 * finrank K D ∣ finrank K V := by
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
  rw [← half (ρ u) (ρ v) hu hv]
  exact Nat.mul_dvd_mul_left 2 (division (restrict (ρ.comp f) _ stable))

end Kap15.ActionRank
