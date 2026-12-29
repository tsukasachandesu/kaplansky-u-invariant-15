import H4TowerOddKeep

/-! # 対角形式の偶 Clifford 作用を正規化した反交換系に変換する

H4Brauer.representationBound の座標ベクトルと H4Index.fromFrame の構成を
互いに逆の向きに使う。両側で最初の座標を固定する。
-/
noncomputable section
namespace H4.Tower.Compare
open Kap15 Kap15.Index Kap15.Nine Module CliffordAlgebra
open PfTenKNEvenCliffordBaseChange
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open QuadraticMap
variable {K D : Type} [Field K] [Ring D] [Algebra K D] {m : ℕ}

def quotients (a : Fin (m+1) → K) (i : Fin m) : K := -(a 0)⁻¹ * a i.succ

theorem frame_iff [Invertible (2 : K)] {a : Fin (m+1) → K} (ha : a 0 ≠ 0) :
    Nonempty (even (Diag a) →ₐ[K] D) ↔ Frame (A := D) (quotients a) := by
  let e := removeLine (neg_ne_zero.mpr (inv_ne_zero ha)) (diagonalIsometry a ha)
  let w := quotients a
  constructor
  case mpr =>
    rintro ⟨g, hs, ht⟩
    let f : CliffordAlgebra (Diag w) →ₐ[K] D :=
      CliffordAlgebra.lift _ ⟨letters g, letters_square hs ht⟩
    exact ⟨f.comp e.toAlgHom⟩
  rintro ⟨f⟩
  let r : CliffordAlgebra (Diag w) →ₐ[K] D := f.comp e.symm.toAlgHom
  let v (i : Fin m) := (Pi.single i 1 : Fin m → K)
  change Frame (A := D) w
  refine ⟨fun i => r (ι (Diag w) (v i)),?_,?_⟩
  · intro i
    rw [← map_mul,ι_sq_scalar,AlgHom.commutes]
    simp [Diag,v,weightedSumSquares_apply,Pi.single_apply]
  · intro i j hij
    apply eq_neg_of_add_eq_zero_left
    rw [← map_mul r,← map_mul r,← map_add r,ι_mul_ι_add_swap]
    have hp : polar (Diag w) (v i) (v j) = 0 := by
      simp only [Diag,polar,weightedSumSquares_apply,smul_eq_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = i
      · subst k; simp [v,Pi.single_eq_of_ne hij]
      · simp [v,Pi.single_eq_of_ne hk]
    rw [hp,map_zero,map_zero]

#print axioms frame_iff
end H4.Tower.Compare
end
