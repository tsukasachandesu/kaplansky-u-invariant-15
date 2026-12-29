import H4BInitialModels
import H4BSpanTests

/-! # 初期段　法 2 で通常の Chow 群を張る固有源だけを試す -/
noncomputable section
open AlgebraicGeometry CategoryTheory Kaplansky Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.IAS H4.LM.Corrected H4.LM.Truncated H4.Work.T10
open H4.Work.T09.Seed H4.Work.T09.GrNumbers H4.Work.T10.Family
namespace H4.Stacks433.B
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] H4.Work.T10.Family.noethStage H4.Work.T10.Family.stageIntegral
local notation "ι₀" => RingHom.id K₀


variable (m : Tests) (r : Resolution (proj ι₀))

/-- 初期体では余次元 2・5 で別々の生成族を取れる。 -/
theorem initial_span
    (two : ShortTest (D5.terms @D5.allModels ι₀) r 2)
    (five : ModTwo (D5.terms @D5.allModels ι₀) r 5)
    {S T : Set (Source (proj ι₀))} (s : Spans 2 S) (t : Spans 5 T) :
    let u := D5.terms @D5.allModels ι₀
    TwoTests m u ∧ FiveTest m u ↔
      (∀ W ∈ S, codim W = 2 →
        restrictAll (Initial.h 8) ((corrected u).gen W) ∈ twoGroup m) ∧
      (∀ W ∈ T, codim W = 5 → Initial.h 8 (u W).1 ∈ fiveGroup m) := by
  have : Smooth (proj ι₀) :=
    inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.fst (toBase ι₀) Gr.groundMap))
  let u := canonical (proj ι₀)
  let C := corrected u
  refine ⟨fun h => ⟨fun W _ hw => h.1 W hw,fun W _ hw => h.2 W hw⟩,?_⟩
  rintro ⟨h₂,h₅⟩
  let pr : Carrier (model ι₀) →+ CH Gr.fiber 8 :=
    (Initial.h 8).comp ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
  have all₅ : FiveTest m u := by
    have ev : ∀ y ∈ chow (model ι₀) (5+3), ∀ z : CH (model ι₀) 8,
        (0,(-2 : ℤ) • y,z) ∈ (fiveGroup m).comap pr :=
      fun y hy _ => even_five m hy
    exact t.first r five ((fiveGroup m).comap pr) ev h₅
  have first : FirstTest u r 5 := (first_iff_mod_two _ r 5).mpr five
  have base := (five_iff_models m u r first).mp all₅
  let N := (twoGroup m).comap (restrictAll (Initial.h 8)).toAddMonoidHom
  have kill : C.multiples 2 ≤ N := by
    rintro _ ⟨a,ha,rfl⟩
    have h : (C.v a).2 ∈ pairs u 2 :=
      (multiples_pairs u r 2 _).mp ⟨a,ha,rfl⟩
    rw [pairs_eq_models u r 2 first] at h
    exact initial_pairs m u r base h
  exact ⟨s.second r two N kill h₂,all₅⟩

#print axioms initial_span
end H4.Stacks433.B
end
