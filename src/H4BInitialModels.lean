import H4BInitial
import H4BShort

/-! # 初期段　余次元 2 と 5 の合同式を素サイクルの解消に限る -/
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

variable (m : Tests)
variable (u : Terms (proj ι₀)) (r : Resolution (proj ι₀))

def FiveModels : Prop :=
  ∀ x : model ι₀, pointCodim x = 5 → Initial.h 8 (u (r.model x)).1 ∈ fiveGroup m

def TwoModels : Prop :=
  ∀ x : model ι₀, pointCodim x = 2 →
    restrictAll (Initial.h 8) ((corrected u).gen (r.model x)) ∈ twoGroup m

theorem five_iff_models (f : FirstTest u r 5) :
    FiveTest m u ↔ FiveModels m u r := by
  refine ⟨fun h x hx => h _ ((codim_model r x).trans hx),?_⟩
  intro h W hw
  obtain ⟨a,ha,ea⟩ := f W hw
  change Initial.h 8 (u W).1 ∈ fiveGroup m
  have hm : W.degree • Initial.h 8 (u (r.model W.image)).1 ∈ fiveGroup m := by
    by_cases hz : W.degree = 0
    · rw [hz,zero_zsmul]
      exact (fiveGroup m).zero_mem
    exact (fiveGroup m).zsmul_mem (h W.image ((pointCodim_image W hz).trans hw)) _
  rw [sub_eq_iff_eq_add.mp ea,map_add,map_zsmul (Initial.h 8) W.degree]
  exact (fiveGroup m).add_mem (even_five m ha) hm

theorem initial_pairs (five : FiveModels m u r) {z : CH (model ι₀) 8 × CH (model ι₀) 8}
    (hz : z ∈ modelPairs u r 2) :
    restrictAll (Initial.h 8) (0,z) ∈ twoGroup m := by
  unfold modelPairs at hz
  induction hz using AddSubgroup.closure_induction with
  | mem z h =>
    rcases h with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
    · change (Initial.h 8 0,Initial.h 8 ((-2 : ℤ) • prime 8 x),
        Initial.h 8 ((-2 : ℤ) • (u (r.model x)).1)) ∈ twoGroup m
      rw [map_zero]
      exact tail_two m (AddSubgroup.subset_closure ⟨x,hx,rfl⟩) (five x hx)
    · change (Initial.h 8 0,Initial.h 8 0,Initial.h 8 ((4 : ℤ) • y)) ∈ twoGroup m
      rw [map_zero]
      exact four_two m hy
  | zero =>
    change restrictAll (Initial.h 8) 0 ∈ twoGroup m
    rw [map_zero]
    exact (twoGroup m).zero_mem
  | add a b _ _ ha hb =>
    have h := (twoGroup m).add_mem ha hb
    rwa [← map_add,Prod.mk_add_mk,zero_add] at h
  | neg a _ ha =>
    have h := (twoGroup m).neg_mem ha
    rwa [← map_neg,Prod.neg_mk,neg_zero] at h

theorem two_iff_models (f : ModelTest u r 2) (five : FiveModels m u r) :
    TwoTests m u ↔ TwoModels m u r := by
  refine ⟨fun h x hx => h _ ((codim_model r x).trans hx),?_⟩
  intro h W hw
  let C := corrected u
  let R := restrictAll (Initial.h 8)
  change R (C.gen W) ∈ twoGroup m
  have hm : W.degree • R (C.gen (r.model W.image)) ∈ twoGroup m := by
    by_cases hz : W.degree = 0
    · rw [hz,zero_zsmul]
      exact (twoGroup m).zero_mem
    exact (twoGroup m).zsmul_mem (h W.image ((pointCodim_image W hz).trans hw)) _
  have eq : C.gen W - W.degree • C.gen (r.model W.image) =
      (0,u W - W.degree • u (r.model W.image)) := by
    apply Prod.ext
    · change W.degree • prime 8 W.image -
        W.degree • ((r.model W.image).degree • prime 8 (r.model W.image).image) = 0
      rw [(r.model W.image).degree_eq_of_birational (r.dim _) (r.birational _),
        one_zsmul,r.image,sub_self]
    · rfl
  have hd := initial_pairs m u r five (f W hw)
  rw [← eq,map_sub,map_zsmul] at hd
  change R (C.gen W) - W.degree • R (C.gen (r.model W.image)) ∈ twoGroup m at hd
  have a := (twoGroup m).add_mem hd hm
  rwa [sub_add_cancel] at a

/-- 二つの初期試験の全称量化を解消の選択一つに縮める。 -/
theorem initial_iff_models (deg : (corrected u).DegreeFormula r 2) (f : FirstTest u r 5) :
    TwoTests m u ∧ FiveTest m u ↔ TwoModels m u r ∧ FiveModels m u r := by
  have e := (degree_iff_models u r 2 f).mp deg
  rw [five_iff_models m u r f]
  exact ⟨fun h => ⟨(two_iff_models m u r e h.2).mp h.1,h.2⟩,
    fun h => ⟨(two_iff_models m u r e h.2).mpr h.1,h.2⟩⟩

/-- D5 の保存と同じ短い判定を初期の体で用いる。 -/
theorem initial_short
    (two : ShortTest (D5.terms @D5.allModels ι₀) r 2)
    (five : ModTwo (D5.terms @D5.allModels ι₀) r 5) :
    let t := D5.terms @D5.allModels ι₀
    TwoTests m t ∧ FiveTest m t ↔ TwoModels m t r ∧ FiveModels m t r := by
  have : Smooth (proj ι₀) :=
    inferInstanceAs (Smooth (CategoryTheory.Limits.pullback.fst (toBase ι₀) Gr.groundMap))
  let M := D5.allModels ι₀
  exact initial_iff_models m _ r ((degree_iff_short M r 2).mpr two)
    ((first_iff_mod_two M r 5).mpr five)

#print axioms initial_iff_models
#print axioms initial_short
end H4.Stacks433.B
end
