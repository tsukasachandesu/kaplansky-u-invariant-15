import H4TowerDeltaParity
import H4TowerNinePower
import H4TowerScalarInitial

/-! # 初期の第 8 行を補正次数に移し、第八冪で差 4 を実現する -/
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


open TowerNine H4.Work.T09.Direct H4.CommonField.Eighth H4.Stacks433.Two
open H4.Generic.Cycles.Low H4.Stacks433.Two.Euler
set_option maxRecDepth 4096
variable {τ : Symmetric.F →+* ℂ} {σ : F →+* ℂ}

theorem test_eq (h : σ.comp f = H4.CommonField.root τ) (x : CH (model f) 8) :
    TowerScalar.test h 8 x = reading f 8 x := by
  suffices e : ∀ {a : K₀ →+* ℂ} (e : σ.comp f = a),
      Direct.read (closedTests a) 8 (toTarget e 8 x) = reading f 8 x from e h
  rintro a rfl
  exact read_closed f σ 8 x

def Initial : Prop :=
  ∀ x ∈ (Ground.group (RingHom.id K₀)).M 2, Family.Initial.h 8 x.1 = 0 →
    ∀ z, reduce 8 z = x.2.2 → (256:ℤ) ∣ adjusted (RingHom.id K₀) z

theorem initial_iff (τ : Symmetric.F →+* ℂ) : TowerScalar.InitialZero τ ↔ Initial := by
  let f₀ := RingHom.id K₀
  have e (x : CH (model f₀) 8) :
      Direct.read (topTests τ) 8 (baseRes f₀ (H4.CommonField.root τ) 8 x) = reading f₀ 8 x :=
    read_closed f₀ (H4.CommonField.root τ) 8 x
  constructor
  · intro old x hx h z hz
    rw [← reading_iff,hz,← e]
    exact old x hx h
  intro ini x hx h
  rw [e]
  obtain ⟨z,hz⟩ := reduce_surjective 8 x.2.2
  rw [← hz,reading_iff]
  exact ini x hx h z hz

def power (f : K₀ →+* F) : CH (model f) 0 :=
  applyList (Ground.Q f) (List.replicate 8 0) (basePoint f)

theorem power_base (f : K₀ →+* F) (g : F →+* E) :
    baseRes f g 0 (power f) = power (g.comp f) := by
  have := charZero_stage f
  have := charZero_stage (g.comp f)
  have u : baseRes f g 0 (basePoint f) = basePoint (g.comp f) :=
    field_unit (model_square f g rfl) 0
  rw [power,apply_base,u]
  rfl

/-- 一般の Chow 類に対する二つの読みに差がない、という強化は偽。 -/
theorem power_gap (h : σ.comp f = H4.CommonField.root τ) :
    ninth f (reduce 8 (power f)) = 0 ∧ reading f 8 (reduce 8 (power f)) = 4 := by
  have az := TowerNine.square_zero τ
  have bz := top_eighth τ
  change H4.FlagTests.modEight (rawTest _ (closed_even (H4.CommonField.root τ)) 9)
    (reduce 8 (targetWord τ (List.replicate 8 0))) = 0 at az
  change Direct.read (topTests τ) 8 (reduce 8 (targetWord τ (List.replicate 8 0))) = 4 at bz
  rw [actual_word] at az bz
  have e : ∀ {a : K₀ →+* ℂ} (e : σ.comp f = a),
      H4.FlagTests.modEight (rawTest _ (closed_even a) 9) (reduce 8 (power a)) =
        ninth f (reduce 8 (power f)) ∧
      Direct.read (closedTests a) 8 (reduce 8 (power a)) = reading f 8 (reduce 8 (power f)) := by
    rintro a rfl
    rw [← power_base,← mod8_reduce,← baseRes8]
    exact ⟨ninth_closed f σ _, read_closed f σ 8 _⟩
  exact ⟨(e h).1.symm.trans az,(e h).2.symm.trans bz⟩

theorem gap_all (hist : Reached F f) :
    Rational.slice f (power f) % 256 = 0 ∧ adjusted f (power f) % 256 = 128 ∧
      extra f (power f) % 128 = 64 := by
  obtain ⟨τ⟩ := H4.CommonField.generic
  have := countableBase
  have := countableStage hist
  obtain ⟨σ,h⟩ := H4.CommonField.extend f (H4.CommonField.root τ)
  obtain ⟨a,b⟩ := power_gap h
  rw [ninth_zero] at a
  rw [reading_four] at b
  rw [adjusted] at b ⊢
  omega

#check initial_iff
#check gap_all
#print axioms test_eq
#print axioms initial_iff
#print axioms power_base
#print axioms power_gap
#print axioms gap_all
end H4.Stacks433.TowerDelta
end
