import H4Eq10Vertical

/-! # 左核の消滅を指定した微分方向へ変換する -/
noncomputable section
open TrivSqZeroExt MvPolynomial H4.LM.Bertini
namespace H4.Stacks433.Eq10.Transverse
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k K R σ ι : Type} [Field k] [Field K] [CommRing R]
variable [Fintype ι] [Algebra k R]

theorem onto (u : R →+* K) (s : ι → R)
    (h : ∀ (w : ι → K) (r : ι), w r = 1 →
      (∀ d : Derivation k R R, ∑ l, w l * u (d (s l)) = 0) → False)
    (c : ι → K) : ∃ q : R →+* Dual K, (∀ x, (q x).fst = u x) ∧ ∀ l, (q (s l)).snd = c l := by
  classical
  let := u.toAlgebra
  let := (u.comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let L : Derivation k R K →ₗ[K] (ι → K) := {
    toFun d := fun l => d (s l)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have surj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    by_contra ne
    obtain ⟨f,hf,ker⟩ := L.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ne)
    let a (l : ι) := f (Pi.single l 1)
    have eq (v : ι → K) : ∑ l, a l * v l = f v := by
      have e : (∑ l, v l • Pi.single l (1 : K) : ι → K) = v := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply]
      conv => rhs; rw [← e,map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]
    obtain ⟨r,hr⟩ : ∃ r, a r ≠ 0 := by
      by_contra! hz
      apply hf
      ext v
      simp [← eq,hz]
    apply h (fun l => (a r)⁻¹ * a l) r (inv_mul_cancel₀ hr)
    intro d
    let D := (Algebra.linearMap R K).compDer d
    have e : f (L D) = 0 := ker (LinearMap.mem_range_self _ D)
    simp only [mul_assoc,← Finset.mul_sum]
    rw [show ∑ l, a l * u (d (s l)) = 0 from (eq (L D)).trans e,mul_zero]
  obtain ⟨D,hD⟩ := surj c
  refine ⟨pair u D (map_zero _) (by simp) (map_add _) ?_,fun _ => rfl,
    fun l => congrFun hD l⟩
  intro x y
  rw [D.leibniz,Algebra.smul_def,Algebra.smul_def,mul_comm (D x)]
  rfl

#print axioms onto
end H4.Stacks433.Eq10.Transverse
end
