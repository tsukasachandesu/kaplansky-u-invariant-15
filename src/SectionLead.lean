import ChartFractions
import ComplexTau

/-! Leading coefficients of filtered spans over extension fields. -/
noncomputable section
namespace Kap15.Hilbert
open Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
variable {U V W : Submodule F L} {d : ℕ}

theorem section_zero (hv : V.FG) (hu : U.FG) (hz : Lead d (growth V) 0) :
    Lead d (sectionDim V U) 0 := by
  induction U,hu using Submodule.fg_induction with
  | singleton x =>
    by_cases hx : x = 0
    · subst x
      have h : sectionDim V (F ∙ (0:L)) = 0 := by
        ext i
        unfold sectionDim dim
        rw [span_singleton_eq_bot.mpr rfl, Submodule.mul_bot, finrank_bot]
        rfl
      rw [h]
      exact Eventually.of_forall fun i => by simp
    · apply hz.congr
      intro i
      unfold growth sectionDim
      rw [mul_comm,dim_mul hx]
  | sup U W hU hW iU iW =>
    have h := iU.add iW
    rw [zero_add] at h
    apply Lead.of_zero_bound (section_poly hv (hU.sup hW)) _ h
    · intro i; exact Int.natCast_nonneg _
    refine Eventually.of_forall fun i => ?_
    change dim (V^i * (U ⊔ W)) ≤ dim (V^i * U) + dim (V^i * W)
    rw [Submodule.mul_sup]
    have hh := dim_sup _ _ ((hv.pow i).mul hU) ((hv.pow i).mul hW)
    have hp : 0 ≤ dim (V^i * U ⊓ V^i * W) := Int.natCast_nonneg _
    omega

variable (E) in
def extend (U : Submodule F L) := span E (U : Set L)

theorem extend_pow (U : Submodule F L) (i : ℕ) :
    extend E (U^i) = (extend E U)^i := by
  induction i with
  | zero =>
    rw [pow_zero, pow_zero, extend, Submodule.one_eq_span, span_span_of_tower,
      Submodule.one_eq_span]
  | succ i ih =>
    rw [pow_succ, pow_succ, ← ih]
    unfold extend
    rw [Submodule.mul_def, span_span_of_tower, span_mul_span]

theorem extend_space {n : ℕ} (x : Fin n → L) :
    extend E (space F x) = space E x := span_span_of_tower F E _

theorem section_lead {Z : Submodule F E} (hw : Z.FG) (h1 : 1 ≤ Z)
    (hg : Generates Z) (hz : Lead d (growth Z) 2) (hu : U.FG) :
    Lead d (sectionDim (Z.map (IsScalarTower.toAlgHom F E L).toLinearMap) U)
      (2 * dim (extend E U)) := by
  obtain ⟨k,hk⟩ := squeeze_rank hw h1 hg U hu
  let r := dim (extend E U)
  have h := hz.scale r
  have h' := (hz.shift k).scale r
  rw [mul_comm r 2] at h h'
  apply squeeze h (section_poly (hw.map _) hu) h'
  · apply Eventually.of_forall
    intro i
    unfold r extend dim sectionDim growth
    unfold dim
    exact_mod_cast (hk i).1
  · apply Eventually.of_forall
    intro i
    unfold r extend dim sectionDim growth
    unfold dim
    exact_mod_cast (hk i).2

theorem section_base (hv : V.FG) (h1 : 1 ≤ V) (hg : Generates V)
    (hz : Lead d (growth V) 2) (hu : U.FG) (hu1 : 1 ≤ U) :
    Lead d (sectionDim V U) 2 := by
  have e : extend L U = ⊤ := by
    apply eq_top_iff.mpr
    intro a _
    rw [← mul_one a]
    exact Submodule.smul_mem (extend L U) a (subset_span (Submodule.one_le.mp hu1))
  have hv' : V.map (IsScalarTower.toAlgHom F L L).toLinearMap = V := by
    exact Submodule.map_id V
  have h := section_lead hv h1 hg hz hu
  rw [e,hv',dim,finrank_top,Module.finrank_self] at h
  simpa only [Nat.cast_one,mul_one] using h

theorem section_lower {Z : Submodule F E} (hw : Z.FG) (h1 : 1 ≤ Z)
    (hg : Generates Z) (hu : U.FG) (n : ℕ) :
    dim (extend E U) * growth Z n ≤
      sectionDim (Z.map (IsScalarTower.toAlgHom F E L).toLinearMap) U n := by
  obtain ⟨_,hk⟩ := squeeze_rank hw h1 hg U hu
  unfold extend sectionDim growth dim
  exact_mod_cast (hk n).1

end Kap15.Hilbert
end
