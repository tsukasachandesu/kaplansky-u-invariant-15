import H4TowerNineCorrections

/-! # 補正類や整数代表を量化しない、源の特性数による判定 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.Generic.Cycles.Diagonal H4.Generic.Cycles.Frame H4.LM H4.LM.Truncated H4.LM.Corrected
open H4.LM.BaseChange H4.Work.T09 H4.Work.T10 H4.Work.T10.Family H4.Work.T17
open H4.Stacks433.Two.Ground H4.Stacks433.Two.Ground.Split
open H4.Stacks433.Two.Ground.TopNumbers H4.Stacks433.Two.Ground.Rational
open H4.Stacks433.Eighth.ComplexModel H4.CommonField H4.FlagTests
namespace H4.Stacks433.TowerNine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] noethStage stageIntegral rootsChar
variable {F E : Type} [Field F] [Field E] {f : K₀ →+* F}


open H4.Generic.Cycles.Low
variable (f)
local notation "actualTerms" => D5.terms @D5.allModels f

private theorem one_lift {d : ℤ} (hd : d ∣ 256) (x : CH (model f) 0) :
    Divides f d (reduce 8 x) ↔ d ∣ Rational.slice f x := by
  refine ⟨fun a => a x rfl,?_⟩
  intro hx y hy
  have e : reduce 8 (y - x) = 0 := by rw [map_sub,hy,sub_self]
  have s := (ninth_zero f (y - x)).mp (by rw [e,map_zero])
  rw [map_sub] at s
  exact (dvd_sub_left hx).mp (dvd_trans hd s)

theorem source_first (W : Source (proj f)) (hw : Corrected.codim W = 5)
    {d : ℤ} (hd : d ∣ 256) :
    Divides f d (actualTerms W).1 ↔ d ∣ sourceDegree f W (firstClass f W) := by
  rw [← (corrections f W).1,one_lift f hd,
    slice_fix f (pushed_degree f W (by rw [hw]; decide) (class_grades f W).1),degree_push]

theorem source_second (W : Source (proj f)) (hw : Corrected.codim W = 2)
    {d : ℤ} (hd : d ∣ 256) :
    Divides f d (actualTerms W).2 ↔ d ∣ sourceDegree f W (secondClass f W) := by
  rw [← (corrections f W).2,one_lift f hd,
    slice_fix f (pushed_degree f W (by rw [hw]; decide) (class_grades f W).2),degree_push]

theorem source_iff :
    Good f ↔
    (∀ W : Source (proj f), Corrected.codim W = 2 → (256:ℤ) ∣ sourceDegree f W (secondClass f W)) ∧
    (∀ W : Source (proj f), Corrected.codim W = 5 → (128:ℤ) ∣ sourceDegree f W (firstClass f W)) ∧
    (∀ x : CH (model f) 0, (64:ℤ) ∣ Rational.slice f x) := by
  rw [full_iff]
  exact and_congr (forall_congr' fun W => forall_congr' fun h => source_second f W h (dvd_refl _))
    (and_congr (forall_congr' fun W => forall_congr' fun h => source_first f W h (by decide)) Iff.rfl)

theorem flag_source_iff :
    (∀ x : Family.M₂ (@D5.terms @D5.allModels) f, 2 * ninth f x.val.2.2 = 0) ↔
    (∀ W : Source (proj f), Corrected.codim W = 2 → (128:ℤ) ∣ sourceDegree f W (secondClass f W)) ∧
    (∀ W : Source (proj f), Corrected.codim W = 5 → (64:ℤ) ∣ sourceDegree f W (firstClass f W)) := by
  rw [flag_iff]
  exact and_congr (forall_congr' fun W => forall_congr' fun h => source_second f W h (by decide))
    (forall_congr' fun W => forall_congr' fun h => source_first f W h (by decide))

#check source_iff
#check flag_source_iff
#print axioms source_first
#print axioms source_second
#print axioms source_iff
#print axioms flag_source_iff
end H4.Stacks433.TowerNine
end
