import Mathlib

/-! A patching lemma. Relations that span after setting the motion
parameters to zero span after inverting one polynomial with constant term 1. -/
noncomputable section
namespace Kap15.Moving
open Submodule
open scoped Pointwise

variable {P F M σ τ : Type} [CommRing F] [CommRing P] [Algebra F P]
  [AddCommGroup M] [Module P M] [Fintype σ] [Fintype τ] [DecidableEq σ]

theorem patch_linear (f : P →ₐ[F] F) (v : τ → σ → P) (x : σ → M) (B : Submodule P M)
    (hb : ∀ k, (∑ j, v k j • x j) ∈ B)
    (hs : ∀ i, ∃ s : τ → F, ∀ j, ∑ k, s k * f (v k j) =
      if j = i then 1 else 0) :
    ∃ r : P, f r = 1 ∧ ∀ i, r • x i ∈ B := by
  let J := RingHom.ker f.toRingHom
  let U := span P (Set.range x)
  have hx (i) : x i ∈ U := subset_span (Set.mem_range_self _)
  have hle : U ≤ B ⊔ J • U := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨s,hs⟩ := hs i
    let c (j) := ∑ k, algebraMap F P (s k) * v k j
    have hB : ∑ j, c j • x j ∈ B := by
      simp only [c,Finset.sum_smul,mul_smul]
      rw [Finset.sum_comm]
      exact B.sum_mem fun k _ => by rw [← Finset.smul_sum]; exact B.smul_mem _ (hb k)
    have hJ : ∑ j, ((if j = i then (1:P) else 0) - c j) • x j ∈ J • U := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ?_ (hx j)
      change f _ = 0
      simp only [map_sub,map_sum,map_mul,c,AlgHom.commutes,Algebra.algebraMap_self_apply,
        apply_ite f,map_one,map_zero,hs,sub_self]
    simp only [sub_smul,ite_smul,one_smul,zero_smul,Finset.sum_sub_distrib] at hJ
    have hJ' : x i - ∑ j, c j • x j ∈ J • U := by simpa using hJ
    exact Submodule.mem_sup.mpr ⟨_,hB,_,hJ',by abel⟩
  have hu : U.FG := fg_span (Set.finite_range _)
  obtain ⟨r,hr,hr'⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hu le_rfl hle
  refine ⟨r,?_,fun i => hr' (smul_mem_pointwise_smul _ _ _ (hx i))⟩
  change f (r-1) = 0 at hr
  rwa [map_sub,map_one,sub_eq_zero] at hr

end Kap15.Moving
end

