import MixedEstimate

/-!
# Transfer of growth between two chart fields

If the finite-difference orders of the two coordinate filtrations
differ by one, the fiber dimension over the smaller chart can
increase by at most one. No hypothesis on the field above both
charts other than the two scalar towers is needed.
-/

namespace Kap15.Hilbert
open Module Submodule Filter Kap15.Hilbert.Graded
open scoped Pointwise
variable {F K T E : Type} [Field F] [CharZero F] [Field K] [Field E] [Field T]
    [Algebra F K] [Algebra K T] [Algebra F T] [IsScalarTower F K T]
    [Algebra F E] [Algebra E T] [IsScalarTower F E T]
    {X : Submodule F K} {Z : Submodule F E} {V W U : Submodule F T} {d k : ℕ}

theorem transfer_growth (hX : X.FG) (h1 : 1 ≤ X) (hg : Generates X)
    (hx : Lead (d+1) (growth X) 2)
    (hV : X.map (IsScalarTower.toAlgHom F K T).toLinearMap = V)
    (hw : Z.FG) (h2 : 1 ≤ Z) (hg' : Generates Z)
    (hy : Lead d (growth Z) 2)
    (hW : Z.map (IsScalarTower.toAlgHom F E T).toLinearMap = W)
    (hu : U.FG) (hd : TailDeg k (sectionDim (extend K W) (extend K U))) :
    TailDeg (k+1) (sectionDim (extend E V) (extend E U)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hv : V.FG := by rw [←hV];exact hX.map _
  have hw' : W.FG := by rw [←hW];exact hw.map _
  have h3 : (1 : Submodule F T) ≤ W := by
    rw [←hW,Submodule.one_le]
    exact ⟨1,Submodule.one_le.mp h2,map_one (IsScalarTower.toAlgHom F E T)⟩
  by_cases h₀ : extend K U = ⊥
  · have hU : U = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have ht : x ∈ extend K U := subset_span hx
      rwa [h₀,Submodule.mem_bot] at ht
    have hz : sectionDim (extend E V) (extend E U) = 0 := by
      funext n
      have he : extend E U = ⊥ := by
        apply eq_bot_iff.mpr
        apply span_le.mpr
        intro x hx
        change x ∈ U at hx
        rwa [hU,Submodule.mem_bot] at hx
      unfold sectionDim dim
      rw [he,Submodule.mul_bot,finrank_bot]
      rfl
    rw [hz]
    exact ⟨0,fun _ _ => by simp⟩
  cases k with
  | zero =>
    have h₄ : 1 ≤ extend K W := Submodule.one_le.mpr (subset_span (Submodule.one_le.mp h3))
    obtain ⟨n,hn⟩ := (tail_iff.mp (growth_of_sections hw'.span hu.span h₀ hd)).exists
    have he : 1 ≤ (extend K W)^n := by
      simpa only [pow_zero] using power_grows h₄ (Nat.zero_le n)
    have hp := dim_le he (hw'.span.pow n)
    change growth (extend K W) n = 0 at hn
    rw [dim_one] at hp
    exact (one_ne_zero (α := ℤ) (le_antisymm (hp.trans_eq hn) zero_le_one)).elim
  | succ k =>
    obtain ⟨N,m,hm,hres⟩ := mixed_power_bound hX h1 hg hV hw' h3 hu h₀ hd
    have hf := (section_lead hX h1 hg hx ((hw'.pow N).mul hu)).stride hm
    rw [hV] at hf
    have ht := hf.next.times_shift_pow k
    rw [show d+1+1+k = d+(k+1+1) by omega] at ht
    apply fiber_degree hy ht (section_poly hv.span hu.span)
      (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
    apply Eventually.of_forall
    intro i
    have h := section_lower hw h2 hg' ((hv.pow i).mul hu) i
    rw [hW,extend_product,extend_pow] at h
    exact h.trans (hres i)

end Kap15.Hilbert

#print axioms Kap15.Hilbert.transfer_growth
