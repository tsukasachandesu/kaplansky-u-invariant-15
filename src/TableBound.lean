import SectionLead
import Dilation

/-! Growth of the family of fibers of a map of quadrics. -/
noncomputable section
namespace Kap15.Hilbert
open Filter Submodule Kap15.Hilbert.Graded
open scoped Pointwise

variable {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
variable {U V W : Submodule F L}

theorem diagonal_upper (hv : V.FG) (h1 : 1 ≤ V) (hg : Generates V)
    (hw : W.FG) : ∃ k : ℕ, 0 < k ∧
      ∀ n : ℕ, dim (W^n * V^n) ≤ growth V (k*n) := by
  have hit : (W : Set L) ⊆ span L ((1 : Submodule F L) : Set L) := by
    intro x _
    rw [← mul_one x]
    exact Submodule.smul_mem _ x (subset_span (Submodule.one_le.mp le_rfl))
  obtain ⟨k,z,_,hz,hr⟩ := clear_many h1 hg W hw hit
  have hsub : (F ∙ z) * W ≤ V^k := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_span_singleton_mul.mp hx
    have h := hr a ha
    rw [show V^k • (1 : Submodule F L) = V^k from mul_one (V^k)] at h
    exact h
  refine ⟨k+1,Nat.succ_pos _,fun n => ?_⟩
  have hzpow : (F ∙ z)^n = F ∙ z^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Submodule.one_eq_span]
    | succ n ih => rw [pow_succ,ih,span_mul_span,Set.singleton_mul_singleton,pow_succ]
  have hs := pow_incl hsub n
  rw [mul_pow, ← pow_mul, hzpow] at hs
  rw [← dim_mul (pow_ne_zero n hz), ← mul_assoc]
  apply dim_le _ (hv.pow _)
  rw [Nat.succ_mul,pow_add]
  exact Submodule.smul_mono hs le_rfl

theorem affine_fiber {Z : Submodule F E} (hv : V.FG) (h1 : 1 ≤ V) (hg : Generates V)
    (hx : Lead 14 (growth V) 2) (hw : Z.FG) (h2 : 1 ≤ Z) (hg' : Generates Z)
    (hy : Lead 13 (growth Z) 2) :
    ∃ (s N : ℕ), ∀ n ≥ N,
      Module.finrank E ((extend E V)^(n+1) : Submodule E L) =
        Module.finrank E ((extend E V)^n : Submodule E L) + s := by
  let p := IsScalarTower.toAlgHom F E L
  let W := Z.map p.toLinearMap
  obtain ⟨k,hk,hl⟩ := diagonal_upper hv h1 hg (hw.map p.toLinearMap)
  have hb : ∀ n, growth (extend E V) n * growth Z n ≤ growth V (k*n) := by
    intro n
    have t := section_lower hw h2 hg' (hv.pow n) n
    rw [extend_pow] at t
    exact t.trans (hl n)
  have hr := polynomial_growth (show (extend E V).FG from hv.span)
  have hc := fiber_bound hy hx hr (fun i => Int.natCast_nonneg _) (fun i => Int.natCast_nonneg _) hk hb
  obtain ⟨s,N,h⟩ := linear_region hc (fun i => Int.natCast_nonneg _)
  refine ⟨s,N,fun n hn => ?_⟩
  have eq := h n hn
  unfold growth dim at eq
  exact_mod_cast eq

end Kap15.Hilbert
end
