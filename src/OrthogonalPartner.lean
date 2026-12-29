import ResidueIndex

/-!
# A common anisotropic orthogonal and two partners

Two prescribed vectors in dimension greater than four admit a
common orthogonal of nonzero norm. Projecting dual vectors off
this orthogonal preserves their pairings with the given vectors.
-/

namespace Kap15.Hilbert
open Module QuadraticMap
variable {K V : Type} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (q : QuadraticForm K V) {x y : V}

theorem anisotropic_orthogonal (hq : q.Nondegenerate) (hd : 4 < finrank K V) (x y : V) :
    ∃ z, q z ≠ 0 ∧ polar q z x = 0 ∧ polar q z y = 0 := by
  let f : V →ₗ[K] (Fin 2 → K) := LinearMap.pi (fun i => q.polarBilin (![x,y] i))
  let W := LinearMap.ker f
  have hdim : finrank K V ≤ 2 + finrank K W := by
    have he := f.finrank_range_add_finrank_ker
    have hle := f.range.finrank_le
    rw [Module.finrank_pi,Fintype.card_fin] at hle
    exact he ▸ Nat.add_le_add_right hle _
  have hex : ∃ z ∈ W, q z ≠ 0 := by
    by_contra! h
    have hle : W ≤ LinearMap.BilinForm.orthogonal q.polarBilin W := by
      intro u hu
      apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
      intro v hv
      change q (v+u) - q v - q u = 0
      rw [h _ (W.add_mem hv hu),h _ hv,h _ hu,sub_zero,sub_zero]
    have h' := Submodule.finrank_mono hle
    rw [LinearMap.BilinForm.finrank_orthogonal (nondegenerate_polar_iff.mpr hq)] at h'
    omega
  obtain ⟨z,hz,hz'⟩ := hex
  have he : f z = 0 := hz
  exact ⟨z,hz',(polar_comm _ _ _).trans (congrFun he 0),
    (polar_comm _ _ _).trans (congrFun he 1)⟩

omit [FiniteDimensional K V] in
theorem project_off {z : V} (hz : q z ≠ 0) (w : V) :
    ∃ v, polar q z v = 0 ∧ ∀ x, polar q z x = 0 → polar q x v = polar q x w := by
  have h : polar q z z ≠ 0 := by
    rw [polar_self,two_smul,← two_mul]
    exact mul_ne_zero (Invertible.ne_zero _) hz
  let r := -(polar q z w) / polar q z z
  refine ⟨w + r • z,?_,?_⟩
  · rw [polar_add_right,polar_smul_right,smul_eq_mul,show r * polar q z z = _ from
      div_mul_cancel₀ _ h, add_neg_cancel]
  · intro x hx
    rw [polar_add_right,polar_smul_right,polar_comm q x z,hx,smul_zero,add_zero]

theorem orthogonal_partners (hq : q.Nondegenerate) (hd : 4 < finrank K V)
    (li : LinearIndependent K ![x,y]) :
    ∃ z u v, q z ≠ 0 ∧ polar q z x = 0 ∧ polar q z y = 0 ∧
      polar q z u = 0 ∧ polar q z v = 0 ∧
      polar q x u ≠ 0 ∧ polar q y v ≠ 0 ∧ polar q x v = 0 := by
  obtain ⟨z,hz,hx,hy⟩ := anisotropic_orthogonal q hq hd x y
  obtain ⟨r,s,hr,hs,hxs⟩ := ResidueIndex.partners q hq li
  obtain ⟨u,hu,hu'⟩ := project_off q hz r
  obtain ⟨v,hv,hv'⟩ := project_off q hz s
  exact ⟨z,u,v,hz,hx,hy,hu,hv,(hu' x hx).trans_ne hr,(hv' y hy).trans_ne hs,
    (hv' x hx).trans hxs⟩

end Kap15.Hilbert
