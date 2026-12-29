import H4TowerDeltaFlag
import H4TowerScalarLoss

/-! # H4 が破れる段での二種類の合同式の失敗 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}


open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2 Kaplansky
open H4.Generic.Cycles.Low

/-- 第 8 行の値 4 を、余分な Q₈ を含む次数の一ビットで二つに分ける。 -/
theorem alternatives (hist : Reached F f) (z : CH (model f) 0) :
    reading f 8 (reduce 8 z) = 4 ↔
      (Rational.slice f z % 256 = 128 ∧ extra f z % 128 = 0) ∨
      (Rational.slice f z % 256 = 0 ∧ extra f z % 128 = 64) := by
  have h := extra_reached f hist z
  rw [reading_four,adjusted]
  omega

theorem parity_zero (hist : Reached F f) (z : CH (model f) 0) (h : reduce 2 z = 0) :
    (128:ℤ) ∣ extra f z := by
  have e := extra_mod_two f hist z 0 (h.trans (map_zero _).symm)
  have z0 : extra f 0 = 0 := by
    rw [extra_degree]
    simp only [poly,map_zero,smul_zero,add_zero,sub_zero]
  rw [z0] at e
  omega

/-- 第二補正が mod 2 で 0 の場合、後者の枝は起きない。 -/
theorem even_criterion (hist : Reached F f) (z : CH (model f) 0) (hz : reduce 2 z = 0) :
    reading f 8 (reduce 8 z) = 0 ↔ (256:ℤ) ∣ Rational.slice f z := by
  rw [(same_iff f z).mpr (parity_zero hist z hz),TowerNine.ninth_zero]

def Failure (f : K₀ →+* F) : Prop :=
  ∃ (y : Family.M₂ (@D5.terms @D5.allModels) f) (z : CH (model f) 0),
    y.val.1 = 0 ∧ reduce 8 z = y.val.2.2 ∧
      ((Rational.slice f z % 256 = 128 ∧ extra f z % 128 = 0) ∨
       (Rational.slice f z % 256 = 0 ∧ extra f z % 128 = 64 ∧ reduce 2 z ≠ 0))

theorem fail_iff {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ}
    (h : σ.comp f = H4.CommonField.root τ) (hist : Reached F f) :
    Failure f ↔ ∃ y : Family.M₂ (@D5.terms @D5.allModels) f,
       y.val.1 = 0 ∧ TowerScalar.test h 8 y.val.2.2 = 4 := by
  constructor
  · rintro ⟨y,z,hy,e,fail⟩
    refine ⟨y,hy,?_⟩
    rw [test_eq h,← e,alternatives hist]
    exact fail.imp_right fun t => ⟨t.1,t.2.1⟩
  rintro ⟨y,hy,bad⟩
  obtain ⟨z,e⟩ := reduce_surjective 8 y.val.2.2
  refine ⟨y,z,hy,e,?_⟩
  rw [test_eq h,← e,alternatives hist] at bad
  refine bad.imp_right fun t => ⟨t.1,t.2,fun hz => ?_⟩
  have := parity_zero hist z hz
  omega

/-- 複素埋め込みを量化せず、旧総和を満たす段での障害を得る。 -/
theorem obstruction (bad : ¬ H4) :
    ¬ Initial ∨
    ∃ (F : Type) (_ : Field F) (f : K₀ →+* F) (q : Fin 16 → F)
      (_ : Fact (∀ r : Rat14 F, r^2 ≠ rad q + 0*r)),
      let g := algebraMap F (Quad q)
      Reached F f ∧ Aniso (Kap15.coeff f) ∧ Aniso q ∧
        (∀ x : Family.M₂ (@D5.terms @D5.allModels) f,
          reading f 8 x.val.2.2 + 4 * reading f 1 x.val.1 = 0) ∧
        ((∃ y : model (g.comp f), Order.coheight y = 2 ∧ prime 2 y ∉ (baseRes f g 2).range) ∨
          Failure (g.comp f)) := by
  obtain ⟨τ⟩ := H4.CommonField.generic
  rcases TowerScalar.obstruction_of_not_h4 τ bad with no|⟨F,i,f,hist,_,ha,q,hq,hn,ρ,h,old,fail⟩
  · exact .inl fun a => no ((initial_iff τ).mpr a)
  let g := algebraMap F (Quad q)
  refine .inr ⟨F,i,f,q,hn,hist,ha,hq,?_,fail.imp_right (fail_iff h (Reached.extend hist q hq)).mpr⟩
  have e : (ρ.comp g).comp f = H4.CommonField.root τ := h
  have one (x : CH (model f) 8) : TowerScalar.test e 1 x = reading f 1 x := by
    suffices u : ∀ {a : K₀ →+* ℂ} (w : (ρ.comp g).comp f = a),
        Direct.read (closedTests a) 1 (toTarget w 8 x) = reading f 1 x from u e
    rintro a rfl
    exact read_closed f _ 1 _
  intro x
  rw [← test_eq e,← one]
  exact old x

#check obstruction
#check alternatives
#print axioms alternatives
#print axioms parity_zero
#print axioms even_criterion
#print axioms fail_iff
#print axioms obstruction
end H4.Stacks433.TowerDelta
end
