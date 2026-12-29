import H4SplitDiagonal

/-! Extend one chosen frame over the splitting field to all residue fields
of the split scheme. Coordinates are transported block by block. -/
noncomputable section
open TensorProduct Kap15
namespace H4.Orthogonal.BigCell
variable {K L : Type} [Field K] [Field L] {m n : ℕ}
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false

section
variable [Algebra K L]

private def ambientEquiv (m : ℕ) : L ⊗[K] Ambient m K ≃ₗ[L] Ambient m L :=
  (prodRight K L L _ _).trans ((piScalarRight K L L (Row m)).prodCongr
    ((prodRight K L L _ _).trans ((piScalarRight K L L (Row m)).prodCongr
      (piScalarRight K L L (Fin 3)))))

private theorem blocks_one (v : Ambient m K) :
    ambientEquiv m (1 ⊗ₜ[K] v : L ⊗[K] Ambient m K) =
      (algebraMap K L ∘ v.1,algebraMap K L ∘ v.2.1,algebraMap K L ∘ v.2.2) := by
  ext i <;> simp [ambientEquiv,Algebra.smul_def]

private theorem entry_one (x : Vec K n) :
    piScalarRight K L L (Fin n) (1 ⊗ₜ[K] x) = algebraMap K L ∘ x := by
  ext i
  simp [Algebra.smul_def]

/-- Transport commutes with evaluating the split frame on every rational vector. -/
private theorem extend_frame {a : Fin n → K} (e : Frame (Diag a) m) :
    ∃ E : Frame (Diag (algebraMap K L ∘ a)) m, ∀ v : Ambient m K,
      E.e (algebraMap K L ∘ v.1,algebraMap K L ∘ v.2.1,algebraMap K L ∘ v.2.2) =
        algebraMap K L ∘ e.e v := by
  let A := ambientEquiv (K:=K) (L:=L) m
  let T := (e.e.baseChange K L _ _).trans (piScalarRight K L L (Fin n))
  have ht (v : Ambient m K) : T (1 ⊗ₜ[K] v) = algebraMap K L ∘ e.e v :=
    entry_one (e.e v)
  have hq : (Diag (algebraMap K L ∘ a)).comp T.toLinearMap =
      (quadratic m L).comp A.toLinearMap := by
    apply baseChange_ext (R:=K) (A:=L) (M₂:=Ambient m K) (N₁:=L)
    intro v
    change Diag _ (T (1 ⊗ₜ[K] v)) = quadratic m L (A (1 ⊗ₜ[K] v))
    rw [ht,extend_diag,e.split,quadratic_eval,blocks_one]
    simp [form,dot,map_sum]
  have hs (v : Ambient m L) : Diag (algebraMap K L ∘ a) (T (A.symm v)) = form v := by
    have h := DFunLike.congr_fun hq (A.symm v)
    change Diag _ (T (A.symm v)) = quadratic m L (A (A.symm v)) at h
    rwa [A.apply_symm_apply,quadratic_eval] at h
  refine ⟨⟨A.symm.trans T,hs⟩,fun v => ?_⟩
  change T (A.symm _) = _
  rw [← blocks_one v, A.symm_apply_apply,ht]
end

theorem Frame.over {a : Fin n → K} (e : Frame (Diag a) m) (i : K →+* L) :
    ∃ E : Frame (Diag (i ∘ a)) m, direction E = i ∘ direction e ∧
      ∀ v : Ambient m K, E.e (i ∘ v.1,i ∘ v.2.1,i ∘ v.2.2) = i ∘ e.e v := by
  let := i.toAlgebra
  obtain ⟨E,hE⟩ := extend_frame (L:=L) e
  refine ⟨E,?_,hE⟩
  have h := hE (Pi.single 0 1,0,0)
  have he : (algebraMap K L ∘ (Pi.single (0 : Row m) 1 : Row m → K),
      algebraMap K L ∘ (0 : Row m → K),algebraMap K L ∘ (0 : Fin 3 → K)) =
      (Pi.single 0 1,0,0) := by ext j <;> simp [Pi.single_apply]
  rw [he] at h
  exact h

#print axioms Frame.over
end H4.Orthogonal.BigCell
end
