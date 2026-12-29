import H4Eq8Initial
import H4Eq9FlagClosed
import H4Eq10FromEight
import H4TowerDeltaOrdinary

/-! # 初期値と式 (8)–(10) から H4 へ

式 (10) が返す旗・埋め込みで式 (9) を評価し、直前の体の総和だけから一段を進める。
`corrected_obstruction` は H4 の否定を初期値の失敗またはこの一段の失敗に帰着する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Kap15
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Diagonal H4.LM.Truncated
open H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.CommonField
open H4.Stacks433.Two.Ground.Split H4.Stacks433.Two.Ground.TopNumbers
open H4.Stacks433.Two.Ground.Rational
open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R2
namespace H4.Stacks433.TowerDelta
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F : Type} [Field F] {f : K₀ →+* F}

/-- 共通模型の総和は埋め込みの選択によらず、各体の第 8 行と第 1 行で読める。 -/
theorem value_eq_reading {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ}
    (h : σ.comp f = H4.CommonField.root τ) (x : Carrier (model f)) :
    TowerScalar.value h x = reading f 8 x.2.2 + 4 * reading f 1 x.1 := by
  have one (a : CH (model f) 8) : TowerScalar.test h 1 a = reading f 1 a := by
    suffices u : ∀ {b : K₀ →+* ℂ} (w : σ.comp f = b),
        Direct.read (closedTests b) 1 (toTarget w 8 a) = reading f 1 a from u h
    rintro b rfl
    exact read_closed f σ 1 a
  change TowerScalar.test h 8 _ + 4 * TowerScalar.test h 1 _ = _
  rw [test_eq h, one]

/-- 旗上の 2 倍の消滅により、一般ファイバーで総和が消える。 -/
theorem preserve_sum (hist : Reached F f) (s : Fin 16 → F) (hs : Aniso s)
    [Fact (∀ t : Rat14 F, t^2 ≠ rad s + 0*t)]
    (previous : ∀ x : Family.M₂ (@D5.terms @D5.allModels) f,
      reading f 8 x.val.2.2 + 4 * reading f 1 x.val.1 = 0) :
    let f' := (algebraMap F (Quad s)).comp f
    ∀ y : Family.M₂ (@D5.terms @D5.allModels) f',
      reading f' 8 y.val.2.2 + 4 * reading f' 1 y.val.1 = 0 := by
  intro f' y
  obtain ⟨d, ⟨l⟩, _, _, _, _, _, τ, ρ, h, _, sub⟩ := Eq10.eq10_closed hist s hs
  obtain ⟨x, z, U, _, _, _, _, e⟩ := sub y
  have flag := eq9_flag_value l hist previous h U
  rw [flag, add_zero] at e
  simp only [value_eq_reading, previous, add_zero] at e
  exact e

/-- 初期値と一段の保存により、H4 の反例の両方の可能性を排除する。 -/
theorem h4_closed : H4 := by
  by_contra bad
  rcases corrected_obstruction bad with no | ⟨F, inst, f, s, hn, hist, _, hs, previous, fail⟩
  · exact no EulerGeometry.Lines.initial_delta
  exact ((sum_iff (Reached.extend hist s hs)).mp (preserve_sum hist s hs previous)).2 fail

#check @value_eq_reading
#check @preserve_sum
#check @h4_closed
#check of_last h4_closed
#print axioms of_last
#print axioms value_eq_reading
#print axioms preserve_sum
#print axioms h4_closed
end H4.Stacks433.TowerDelta
end
