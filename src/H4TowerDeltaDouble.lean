import H4TowerDeltaOrdinary
import H4TowerDeltaTransfer

/-! # 旗の体での二倍の消滅と初期体からの制限 -/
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


open Kaplansky Kap15.LowFlag
open H4.Generic.Cycles.Low


/-- 制限前後で整数の補正次数は同じである。 -/
theorem double_base (f : K₀ →+* F) (g : F →+* E) (x : CH (model f) 8) :
    2 * reading (g.comp f) 8 (baseRes f g 8 x) = 0 ↔ 2 * reading f 8 x = 0 := by
  obtain ⟨z,rfl⟩ := reduce_surjective 8 x
  rw [H4.Tower.base_reduce, twice_row, twice_row]
  unfold adjusted
  rw [extra_base, Rational.slice_base]

theorem double_iff {g : F →+* E} (onto : H4.Tower.Onto f g 8) :
    (∀ y : Family.M₂ (@D5.terms @D5.allModels) (g.comp f),
      2 * reading (g.comp f) 8 y.val.2.2 = 0) ↔
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) f, 2 * reading f 8 x.val.2.2 = 0) ∧
    (∀ z : Family.M₂ (@D5.terms @D5.allModels) (g.comp f), z.val.1 = 0 →
      ∀ u, reduce 8 u = z.val.2.2 → (128:ℤ) ∣ adjusted (g.comp f) u) := by
  constructor
  · intro all
    constructor
    · intro x
      apply (double_base f g _).mp
      exact all ⟨_,TowerScalar.restrict_mem g x⟩
    intro z _ u hu
    rw [← twice_row, hu]
    exact all z
  rintro ⟨start,ker⟩ y
  obtain ⟨x,z,hz,e⟩ := split_over onto y
  obtain ⟨u,hu⟩ := reduce_surjective 8 z.val.2.2
  have zero := (twice_row (g.comp f) u).mpr (ker z hz u hu)
  rw [hu] at zero
  rw [e]
  change 2 * reading (g.comp f) 8 (baseRes f g 8 x.val.2.2 + z.val.2.2) = 0
  rw [map_add,mul_add,(double_base f g _).mpr (start x),zero,add_zero]

/-- 到達体における二倍の検査でも、初期体の値と制限後の核で十分である。 -/
theorem double_reached (hist : Reached F f) :
    (∀ y : Family.M₂ (@D5.terms @D5.allModels) f, 2 * reading f 8 y.val.2.2 = 0) ↔
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) (RingHom.id K₀),
      2 * reading (RingHom.id K₀) 8 x.val.2.2 = 0) ∧
    (∀ z : Family.M₂ (@D5.terms @D5.allModels) f, z.val.1 = 0 →
      ∀ u, reduce 8 u = z.val.2.2 → (128:ℤ) ∣ adjusted f u) :=
  double_iff (f:=RingHom.id K₀) (g:=f) (H4.Tower.onto_reached hist 8)

#check double_reached
#print axioms double_base
#print axioms double_iff
#print axioms double_reached
end H4.Stacks433.TowerDelta
end
