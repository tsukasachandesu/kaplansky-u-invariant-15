import PathPerp
import PerpBasis
import ThreePlane
import LastCone

/-! Passing from the polar hyperplane to diagonal coordinates preserves
the coordinate space of a point and the degree of any section. -/
noncomputable section
namespace Kap15.Subform
open QuadraticMap Module Submodule
variable {F K : Type} [Field F] [Field K]
    {m n : ℕ} {a : Fin n → F} {u : Fin m → Fin n → F} {b : Fin m → F}

theorem Gram.perp_coords {a z v : Fin 15 → F} {c : Fin 14 → F}
    {u : Fin 14 → Fin 15 → F} (h : Gram a u c)
    (hn : ∀ i, c i ≠ 0) (hv : Q a v ≠ 0) (ho : ∀ j, B a v (u j) = 0)
    (hz : Q a z = 0) (he : B a v z = 0) :
    ∃ y : Fin 14 → F, Q c y = 0 ∧ combine u y = z := by
  have hg := h.cons v rfl ho
  have h0 : ∀ i, (Fin.cons (Q a v) c : Fin 15 → F) i ≠ 0 := by
    intro i
    cases i using Fin.cases
    · exact hv
    · exact hn _
  obtain ⟨y,rfl⟩ := LinearMap.injective_iff_surjective.mp (hg.combine_injective h0) z
  have e := hg.combine_B y 0
  simp only [Fin.cons_zero] at e
  have hy : y 0 = 0 := (mul_eq_zero.mp (e.symm.trans he)).resolve_right hv
  refine ⟨fun i => y i.succ,?_,?_⟩
  · rw [hg.combine_Q] at hz
    unfold Q at hz
    rw [Fin.sum_univ_succ] at hz
    simpa [hy,Q] using hz
  · ext i
    rw [combine_apply,combine_apply]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [hy]

theorem Gram.same_span [Algebra F K] (hg : Gram a u b) (hb : ∀ i, b i ≠ 0)
    (x : Fin m → K) :
    Hilbert.space F (combine (fun i => algebraMap F K ∘ u i) x) = Hilbert.space F x := by
  let j := algebraMap F K
  let y := combine (fun i => j ∘ u i) x
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    rw [combine_apply]
    apply sum_mem
    intro i _
    rw [mul_comm,Function.comp_apply,←Algebra.smul_def]
    exact smul_mem _ _ (subset_span ⟨i,rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    have h : B (j ∘ a) (j ∘ u k) y ∈ Hilbert.space F y := by
      unfold B
      apply sum_mem
      intro i _
      rw [Function.comp_apply,Function.comp_apply,←map_mul]
      change j (a i*u k i) * y i ∈ _
      rw [←Algebra.smul_def]
      exact smul_mem _ _ (subset_span ⟨i,rfl⟩)
    have eq : B (j ∘ a) (j ∘ u k) y = x k * j (b k) := (hg.map j).combine_B x k
    rw [eq,mul_comm,←Algebra.smul_def] at h
    change x k ∈ Hilbert.space F y
    simpa only [←mul_smul,inv_mul_cancel₀ (hb k),one_smul] using
      smul_mem (Hilbert.space F y) (b k)⁻¹ h

theorem diag_Q (a x : Fin n → F) : Diag a x = Q a x := by
  simp only [Diag,Q,weightedSumSquares_apply,smul_eq_mul,pow_two]

theorem Gram.diag (hg : Gram a u b) (x : Fin m → F) :
    Diag a (combine u x) = Diag b x := by rw [diag_Q,diag_Q,hg.combine_Q]

theorem Gram.polar (hg : Gram a u b) (x y : Fin m → F) :
    QuadraticMap.polar (Diag a) (combine u x) (combine u y) =
      QuadraticMap.polar (Diag b) x y := by
  rw [QuadraticMap.polar,←map_add,hg.diag,hg.diag,hg.diag]
  rfl

theorem Gram.perp_map {w : Fin n → F} (hc : ∀ i, B a w (u i) = 0)
    (j : F →+* K) (l : Fin m) :
    B (j ∘ a) (j ∘ w) (j ∘ u l) = 0 := by
  exact (Bmap j a w (u l)).symm.trans (by rw [hc,map_zero])

end Kap15.Subform
end
#print axioms Kap15.Subform.Gram.perp_coords
#print axioms Kap15.Subform.Gram.same_span
