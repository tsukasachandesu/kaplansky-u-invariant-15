import ActionRank
import FrameDomain
import H4Drop

/-! # 奇数次元の差形式の偶 Clifford 代数を表現する

行列単位の議論は Kap15.ActionRank.matrix を使い、核に残る作用そのものを取り出す。
基礎体の拡大と双曲平面の除去では表現の存在だけを運ぶ。
-/
noncomputable section
namespace H4.Tower.Compare
open Kap15 Kap15.Index Kap15.Nine Module CliffordAlgebra
open PfTenKNEvenCliffordBaseChange
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {K L A B : Type} [Field K] [Field L] [Ring A] [Algebra K A]
  [Ring B] [Algebra K B] {n d : ℕ}

def Acts (K A : Type) [Field K] [Ring A] [Algebra K A] (d : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V),
    finrank K V = d ∧ Nonempty (A →ₐ[K] End K V)

theorem Acts.comp (h : Acts K A d) (f : B →ₐ[K] A) : Acts K B d := by
  obtain ⟨V, _, _, _, hv, ⟨ρ⟩⟩ := h
  exact ⟨V, inferInstance, inferInstance, inferInstance, hv, ⟨ρ.comp f⟩⟩

theorem Acts.base (L : Type) [Field L] [Algebra K L] (h : Acts K A d) :
    Acts L (L ⊗[K] A) d := by
  obtain ⟨V, _, _, _, hv, ⟨ρ⟩⟩ := h
  let f := (Module.End.baseChangeHom K L V).comp ρ
  refine ⟨L ⊗[K] V, inferInstance, inferInstance, inferInstance,
    (Module.finrank_baseChange).trans hv, ⟨?_⟩⟩
  exact Algebra.TensorProduct.lift (Algebra.ofId L _) f (fun x y => Algebra.commutes x (f y))

theorem Acts.half (h : Acts K (TwoMat A) (2*d)) : Acts K A d := by
  obtain ⟨V, _, _, _, hrank, ⟨ρ⟩⟩ := h
  let u : Matrix (Fin 2) (Fin 2) A := Matrix.single 0 1 1
  let v : Matrix (Fin 2) (Fin 2) A := Matrix.single 1 0 1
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
  let f : A →ₐ[K] Matrix (Fin 2) (Fin 2) A := Matrix.scalarAlgHom (Fin 2) K
  have commute (d : A) : u * f d = f d * u := by
    ext i j
    change (u * Matrix.diagonal (fun _ : Fin 2 => d)) i j = (Matrix.diagonal (fun _ : Fin 2 => d) * u) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [u, Matrix.single_apply]
  have stable (d : A) (x : V) (hx : x ∈ LinearMap.ker (ρ u)) :
      (ρ.comp f) d x ∈ LinearMap.ker (ρ u) := by
    change ρ u (ρ (f d) x) = 0
    rw [← Module.End.mul_apply, ← map_mul, commute, map_mul, Module.End.mul_apply,
      LinearMap.mem_ker.mp hx, map_zero]
  refine ⟨↥(LinearMap.ker (ρ u)), inferInstance, inferInstance, inferInstance, ?_,
    ⟨ActionRank.restrict (ρ.comp f) _ stable⟩⟩
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((ActionRank.half (ρ u) (ρ v) hu hv).trans hrank)

theorem Acts.not_domain [Module.Finite K A] (h : Acts K A (2^(n+1)))
    (hd : finrank K A = 4^(n+1)) : ¬ NoZeroDivisors A := by
  intro hA
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by rw [hd]; positivity)
  obtain ⟨V, _, _, _, hv, ⟨ρ⟩⟩ := h
  have hdiv := ActionRank.division ρ
  rw [hd,hv] at hdiv
  exact (not_le.mpr (Nat.pow_lt_pow_left (by decide : 2 < 4) (Nat.succ_ne_zero n)))
    (Nat.le_of_dvd (by positivity) hdiv)

#print axioms Acts.base
#print axioms Acts.half
#print axioms Acts.not_domain
end H4.Tower.Compare
end
