import Mathlib

/-!
# Coefficient spaces on independent vectors

Over a tower F ⊆ E ⊆ L, multiplying the F-span of r E-independent
vectors by a finite-dimensional space A in E multiplies its dimension
by dim A.
-/

namespace Kap15.Hilbert
open scoped Pointwise
open Module Submodule
variable {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
variable {r : ℕ} (v : Fin r → L) (A : Submodule F E)

noncomputable def expand : (Fin r → A) →ₗ[F] L where
  toFun p := ∑ i, (p i).val • v i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,smul_assoc]

theorem expand_inj (hv : LinearIndependent E v) :
    Function.Injective (expand v A) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  exact funext fun i => Subtype.ext ((Fintype.linearIndependent_iff.mp hv
    (fun j => (p j).val) hp) i)

theorem expand_range :
    LinearMap.range (expand v A) = A • span F (Set.range v) := by
  classical
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    change (∑ i, (p i).val • v i) ∈ _
    exact sum_mem fun i _ => smul_mem_smul (p i).property (subset_span ⟨i,rfl⟩)
  · refine Submodule.smul_le.mpr ?_
    intro a ha z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      refine ⟨Pi.single i ⟨a,ha⟩,?_⟩
      change (∑ j, ((Pi.single i (⟨a,ha⟩ : A) : Fin r → A) j).val • v j) = _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    | zero => rw [smul_zero];exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add];exact add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact smul_mem _ _ hx

theorem rank_expansion (hv : LinearIndependent E v) (hA : A.FG) :
    finrank F (A • span F (Set.range v) : Submodule F L) = r * finrank F A := by
  have := Module.Finite.of_fg hA
  rw [←expand_range,LinearMap.finrank_range_of_inj (expand_inj v A hv),
    Module.finrank_pi_fintype]
  simp

theorem map_mul_eq_action (U : Submodule F L) :
    (A.map (IsScalarTower.toAlgHom F E L).toLinearMap) * U = A • U := by
  apply le_antisymm
  · refine Submodule.mul_le.mpr ?_
    rintro _ ⟨a,ha,rfl⟩ u hu
    change algebraMap E L a * u ∈ _
    rw [←Algebra.smul_def]
    exact smul_mem_smul ha hu
  · refine Submodule.smul_le.mpr ?_
    intro a ha u hu
    rw [Algebra.smul_def]
    exact mul_mem_mul ⟨a,ha,rfl⟩ hu

end Kap15.Hilbert
