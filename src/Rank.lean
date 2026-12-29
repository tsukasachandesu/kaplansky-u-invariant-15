import Degree

/-!
# Ranks of principal right ideals and matrix corners
-/

namespace Kap15
open Module

section Rank
variable {K : Type} [Field K] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module K A] [Module K B]

theorem finrank_factor [Module.Finite K B] (f : A →ₗ[K] A) (g : B →ₗ[K] B)
    (l : B →ₗ[K] A) (r : A →ₗ[K] B) (h : ∀ x, f x = l (g (r x))) :
    finrank K f.range ≤ finrank K g.range := by
  have he : f = l.comp (g.comp r) := LinearMap.ext h
  rw [he]
  exact Cardinal.toNat_le_toNat ((LinearMap.rank_comp_le_right (g.comp r) l).trans
    (LinearMap.rank_comp_le_left r g)) (rank_lt_aleph0 K g.range)

def pairRange (P : Submodule K A) : P.prod P ≃ₗ[K] (P × P) where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pair_rank [Module.Finite K A] (f : A →ₗ[K] A) :
    finrank K (f.prodMap f).range = 2 * finrank K f.range := by
  rw [LinearMap.range_prodMap, (pairRange f.range).finrank_eq, Module.finrank_prod, two_mul]

end Rank

section Matrix
variable (K : Type) [Field K] {A : Type} [Ring A] [Algebra K A]

noncomputable def rowIn (i : Fin 2) : A × A →ₗ[K] TwoMat A :=
  (Matrix.singleLinearMap K i 0).coprod (Matrix.singleLinearMap K i 1)

def rowOut (i : Fin 2) : TwoMat A →ₗ[K] A × A where
  toFun M := (M i 0, M i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rowIn_apply (i : Fin 2) (x : A × A) :
    rowIn K i x = Matrix.single i 0 x.1 + Matrix.single i 1 x.2 := rfl

theorem rowOut_apply (i : Fin 2) (M : TwoMat A) :
    rowOut K i M = (M i 0, M i 1) := rfl

noncomputable def idealRank (x : A) : ℕ := finrank K (LinearMap.mulLeft K x).range

theorem entry_le_rank [Module.Finite K A] (M : TwoMat A) (i j : Fin 2) :
    2 * idealRank K (M i j) ≤ idealRank K M := by
  unfold idealRank
  rw [← pair_rank]
  apply finrank_factor _ _ (rowOut K i) (rowIn K j)
  intro x
  rw [rowIn_apply, rowOut_apply]
  simp [mul_add, Matrix.mul_single_apply_of_ne]

theorem rank_single_le [Module.Finite K A] (x : A) :
    idealRank K (Matrix.single (0 : Fin 2) (0 : Fin 2) x) ≤ 2 * idealRank K x := by
  unfold idealRank
  rw [← pair_rank]
  apply finrank_factor _ _ (rowIn K 0) (rowOut K 0)
  intro M
  rw [rowIn_apply, rowOut_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single_mul_apply_of_ne]

end Matrix

end Kap15
