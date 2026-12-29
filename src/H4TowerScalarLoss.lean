import H4TowerScalarCuts
import H4TowerScalarInitial
import H4TowerScalarPrime
import CriticalLoss

/-! # H4 が破れるなら、初期表の失敗か、実際の一段での障害がある。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.LM.BaseChange H4.Work.T09 H4.Work.T09.Seed H4.Work.T09.GrNumbers
open H4.Work.T10 H4.Work.T10.Family H4.Work.T17 H4.CommonField
open H4.Stacks433.Eighth.ComplexModel
namespace H4.Stacks433.TowerScalar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
attribute [local instance] noethStage stageIntegral
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}
    {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ} {ρ : E →+* ℂ}

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2 Kaplansky

/-- 法 8 の任意の非零部分群は 4 を含む。定数項を零に保ったまま正規化する。 -/
theorem kernel_four (h : σ.comp f = H4.CommonField.root τ) (x : Family.M₂ (@D5.terms @D5.allModels) f) (hx : x.val.1 = 0)
    (hn : test h 8 x.val.2.2 ≠ 0) :
    ∃ y : Family.M₂ (@D5.terms @D5.allModels) f, y.val.1 = 0 ∧ test h 8 y.val.2.2 = 4 := by
  have mul : ∀ a : ZMod 8, a ≠ 0 → ∃ n : ZMod 8, n * a = 4 := by decide
  obtain ⟨n,e⟩ := mul _ hn
  refine ⟨⟨n.val • x.val, (degreeTwo (D5.terms @D5.allModels f)).nsmul_mem x.property _⟩, ?_, ?_⟩
  · change n.val • x.val.1 = 0
    rw [hx,smul_zero]
  · change test h 8 (n.val • x.val.2.2) = 4
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,e]

/-- 大きい指数を保ち、直前の体で総和が消えている段だけで調べればよい。 -/
def BadStep (τ : Symmetric.F →+* ℂ) : Prop :=
  ∃ (F : Type) (_ : Field F) (f : K₀ →+* F),
    Reached F f ∧ LargeIndex (coeff f) ∧ Aniso (coeff f) ∧
    ∃ (q : Fin 16 → F) (_ : Aniso q) (hn : Fact (∀ r : Rat14 F, r^2 ≠ rad q + 0*r)),
      letI := hn
      let g := algebraMap F (Quad q)
      ∃ (ρ : Quad q →+* ℂ) (h : ρ.comp (g.comp f) = H4.CommonField.root τ),
        (∀ x : Family.M₂ (@D5.terms @D5.allModels) f, value (f:=f) (σ:=ρ.comp g) h x.val = 0) ∧
        ((∃ t : model (g.comp f), Order.coheight t = 2 ∧ prime 2 t ∉ (baseRes f g 2).range) ∨
           ∃ y : Family.M₂ (@D5.terms @D5.allModels) (g.comp f),
           y.val.1 = 0 ∧ test h 8 y.val.2.2 = 4)

private theorem propagate (start : InitialZero τ)
    (safe : ¬ BadStep τ) (hist : Reached F f) (σ : F →+* ℂ) (h : σ.comp f = H4.CommonField.root τ) :
    ∀ x : Family.M₂ (@D5.terms @D5.allModels) f, value h x.val = 0 := by
  induction hist with
  | base =>
    have e : σ = H4.CommonField.root τ := h
    subst σ
    exact (initial_iff τ).mpr start
  | @extend F inst f prior q hq hn ih =>
    let g := algebraMap F (Quad q)
    have old := ih (σ.comp g) h
    have ok : ¬ ((∃ t : model (g.comp f), Order.coheight t = 2 ∧ prime 2 t ∉ (baseRes f g 2).range) ∨
        ∃ y : Family.M₂ (@D5.terms @D5.allModels) (g.comp f),
        y.val.1 = 0 ∧ test h 8 y.val.2.2 = 4) := fun fail =>
      safe ⟨F, inst, f, prior, index_tower prior, aniso_of_value _ old,
        q, hq, hn, σ, h, old, fail⟩
    have cov : Covers f g := Classical.byContradiction fun no => ok (.inl (prime_of_not_covers g no))
    have zero : ∀ y : Family.M₂ (@D5.terms @D5.allModels) (g.comp f), y.val.1 = 0 → test h 8 y.val.2.2 = 0 :=
      fun y hy => Classical.byContradiction fun ne => ok (.inr (kernel_four h y hy ne))
    simpa only [one_mul] using (step_iff g h cov 1 old).mpr
      (fun y hy => (one_mul _).trans (zero y hy))

/-- 既存の H4 自体の否定から、数学的な反例の位置と値を特定する。
    Preservation、Formula、点への HRR を仮定しない。 -/
theorem obstruction_of_not_h4 (τ : Symmetric.F →+* ℂ) (bad : ¬ H4) :
    ¬ InitialZero τ ∨ BadStep τ := by
  by_contra h
  have start : InitialZero τ := Classical.byContradiction fun ne => h (.inl ne)
  apply bad
  apply h4_of_aniso
  intro F inst f hist
  have := countableBase
  have := countableStage hist
  obtain ⟨σ,e⟩ := H4.CommonField.extend f (H4.CommonField.root τ)
  exact aniso_of_value e (propagate start (fun fail => h (.inr fail)) hist σ e)

#check obstruction_of_not_h4
#print axioms kernel_four
#print axioms obstruction_of_not_h4
end H4.Stacks433.TowerScalar
end
