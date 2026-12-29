import GeneralCut4
import SectionLead

/-!
# A reduction with few generators

Repeated general linear cuts reduce a homogeneous generating system
to at most as many elements as the order of a vanishing difference.
-/

namespace Kap15.Hilbert
open Module Submodule Filter Kap15.Hilbert.Graded
open scoped Pointwise

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F L]
    {V W U : Submodule F L} {k : ℕ}

theorem growth_of_sections (hv : V.FG) (hu : U.FG) (hne : U ≠ ⊥)
    (h : TailDeg k (sectionDim V U)) : TailDeg k (growth V) := by
  obtain ⟨x,hx,hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  apply tail_iff.mpr
  apply Lead.of_zero_bound (polynomial_growth hv) _ (tail_iff.mp h) (fun _ => Int.natCast_nonneg _)
  apply Eventually.of_forall
  intro n
  unfold growth sectionDim
  rw [←dim_mul hx₀, mul_comm]
  have hx' : F ∙ x ≤ U := by rw [span_singleton_le_iff_mem];exact hx
  exact dim_le (mul_le_mul' le_rfl hx') ((hv.pow n).mul hu)

section
variable [Infinite F]

theorem cut_smaller (hv : V.FG) (hg : TailDeg k (growth V))
    (hw : W.FG) (hle : W ≤ V) (hwv : ∃ N : ℕ, V^(N+1) = W * V^N)
    (hlt : k < finrank F W) :
    ∃ J : Submodule F L, J.FG ∧ J ≤ V ∧
      (∃ N : ℕ, V^(N+1) = J * V^N) ∧ finrank F J < finrank F W := by
  have : FiniteDimensional F W := Module.Finite.of_fg hw
  have : Nontrivial W := Module.finrank_pos_iff.mp (Nat.zero_lt_of_lt hlt)
  let e : W ≃ₗ[F] (W →ₗ[F] F) := (Module.finBasis F W).toDualEquiv
  let B := e.toLinearMap
  have hn (x : W) (h : ∀ y : W, B x y = 0) : x = 0 := by
    apply e.injective
    rw [map_zero]
    exact LinearMap.ext h
  have hne : ∀ᶠ x in general F W, x ≠ 0 := by
    apply general_event (exists_ne (0 : W))
    intro x hx y
    have hp : x ∉ (⊥ : Submodule F W) := by simpa using hx
    simpa only [smul_zero,add_zero,Submodule.mem_bot] using avoid_quadratic hp y 0
  have hr : W.subtype.range = W := Submodule.range_subtype _
  obtain ⟨v,hv₀,hv'⟩ := (hne.and (general_cutN hv hg hlt W.subtype
    (by rwa [hr]) (by rwa [hr]) B hn)).exists
  let J := (W.subtype.comp (B v).ker.subtype).range
  have hj : J < W := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro _ ⟨x,rfl⟩
      exact x.val.property
    · intro he
      apply hv₀
      apply hn
      intro y
      obtain ⟨x,hx⟩ := he y.property
      have hxy : x.val = y := Subtype.ext hx
      exact hxy ▸ (LinearMap.mem_ker.mp x.property)
  exact ⟨J,hw.of_le hj.le,hj.le.trans hle,hv',Submodule.finrank_lt_finrank_of_lt hj⟩

theorem few_generators (hv : V.FG) (hg : TailDeg k (growth V)) :
    ∃ J : Submodule F L, J.FG ∧ finrank F J ≤ k ∧ ∃ N : ℕ, V^(N+1) = J * V^N := by
  suffices h : ∀ n : ℕ, ∀ W : Submodule F L, W.FG → W ≤ V →
      (∃ N : ℕ, V^(N+1) = W * V^N) → finrank F W ≤ n →
      ∃ J : Submodule F L, J.FG ∧ finrank F J ≤ k ∧ ∃ N : ℕ, V^(N+1) = J * V^N from
    h _ V hv le_rfl ⟨0,by simp⟩ le_rfl
  intro n
  induction n with
  | zero => exact fun W hw _ hr h0 => ⟨W,hw,h0.trans (Nat.zero_le _),hr⟩
  | succ n ih =>
    intro W hw hle hr hdim
    by_cases h : finrank F W ≤ k
    · exact ⟨W,hw,h,hr⟩
    obtain ⟨J,hj,hjv,he,hd⟩ := cut_smaller hv hg hw hle hr (lt_of_not_ge h)
    exact ih J hj hjv he (by omega)

end

theorem few_over [Algebra K L] [Algebra F K] [IsScalarTower F K L]
    [Infinite K] (hw : W.FG) (hg : TailDeg k (growth (extend K W))) :
    ∃ (j N : ℕ) (u : Fin j → L), j ≤ k ∧
      (extend K W)^(N+1) = span K (Set.range u) * (extend K W)^N := by
  obtain ⟨J,hj,hd,N,he⟩ := few_generators hw.span hg
  have : FiniteDimensional K J := Module.Finite.of_fg hj
  let t := Module.finBasis K J
  refine ⟨_,N,J.subtype ∘ t,hd,?_⟩
  rw [Set.range_comp,←Submodule.map_span,t.span_eq,Submodule.map_top,Submodule.range_subtype]
  exact he

end Kap15.Hilbert
