import H4TowerTenBlocks

/-! # 十変数形式の左右五項から Clifford 同型を作る -/
noncomputable section
open Kap15 Kap15.Index Kap15.Nine CliffordAlgebra Module
open QuadraticMap PfTenKNCliffordVolume
namespace H4.Tower.Ten
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 575000

variable {F : Type} [Field F]
variable {D : Type} [Ring D] [Algebra F D]

theorem join_frames [Invertible (2:F)] [FiniteDimensional F D] (dim : finrank F D = 16)
    {w : Fin 10 → F} (hw : ∀ i, w i ≠ 0)
    (hl : Frame (A:=D) (fun i : Fin 5 => w (i.castAdd 5)))
    (hr : Frame (A:=D) (fun j : Fin 5 => -w (Fin.natAdd 5 j))) :
    (∃ s : F, s ^ 2 = -(∏ i, w i)) ∧
      Nonempty (CliffordAlgebra (Diag w) ≃ₐ[F] Matrix (Fin 32) (Fin 32) F) := by
  obtain ⟨l,ls,lt⟩ := hl
  obtain ⟨r,rs,rt⟩ := hr
  let u : Fin 10 → End F (D × D) := Fin.append (left F ∘ l) (right F ∘ r)
  have L (i : Fin 5) : u (i.castAdd 5) = left F (l i) := Fin.append_left _ _ i
  have R (i : Fin 5) : u (Fin.natAdd 5 i) = right F (r i) := Fin.append_right _ _ i
  refine split_data (u:=u) ?_ hw ?_ ?_ (sign F D) sign_sq ?_
  · rw [Module.finrank_prod,dim]
  · intro i
    cases i using Fin.addCases (m:=5) (n:=5) with
    | left i => rw [L]; exact left_sq (ls i)
    | right i => rw [R]; exact right_sq (rs i)
  · intro i j ne
    cases i using Fin.addCases (m:=5) (n:=5) <;>
      cases j using Fin.addCases (m:=5) (n:=5)
    · rw [L,L]
      exact left_anti (lt _ _ (fun e => ne (congrArg (Fin.castAdd 5) e)))
    · rw [L,R]
      exact both_anti _ _
    · rw [R,L,both_anti,neg_neg]
    · rw [R,R]
      exact right_anti (rt _ _ (fun e => ne (congrArg (Fin.natAdd 5) e)))
  · intro i
    cases i using Fin.addCases (m:=5) (n:=5)
    · rw [L]; exact sign_left _
    · rw [R]; exact sign_right _

#print axioms join_frames
end H4.Tower.Ten
end
