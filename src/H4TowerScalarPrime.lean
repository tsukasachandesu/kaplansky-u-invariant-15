import H4TowerScalarStep

/-! # 一段で通常成分の持ち上げが破れた場合の法 2 の素サイクル -/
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


open H4.Work.T05.Weight H4.Generic.Cycles.Frame
variable (g : F →+* E)

/-- 法 2 で素サイクルを持ち上げるとき、持ち上げの斉次性は不要。 -/
theorem covers_of_primes
    (hs : ∀ y : model (g.comp f), Order.coheight y = 2 → prime 2 y ∈ (baseRes f g 2).range) :
    Covers f g := by
  let A := uniform_of_dimension_formula (Low.graded_of_finiteType (proj f))
  let B := uniform_of_dimension_formula (Low.graded_of_finiteType (proj (g.comp f)))
  have sq (x : CH (model f) 0) :
      baseRes f g 0 (projectCH A 0 2 x) = projectCH B 0 2 (baseRes f g 0 x) := by
    have : Flat (modelMap f g rfl) :=
      MorphismProperty.of_isPullback (model_square f g rfl).flip (Gr.fpqc_field g).1.2
    apply project_map A B _ _ 2 x
    rintro n _ ⟨z,hz,rfl⟩
    refine ⟨pullCycle (modelMap f g rfl) z,?_,rfl⟩
    intro t ht
    rw [pull_value] at ht
    split at ht
    · rename_i hg
      exact (coheight_generic _ t hg).trans (hz _ ht)
    contradiction
  have red {T : Scheme.{0}} {x : CH T 0} (hx : x ∈ degree T 0 2) :
      reduce 8 x ∈ degree T 8 2 := by
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨z,hz,rfl⟩
  have comp (m : ℤ) (x : CH (model f) 0) :
      reduce m (baseRes f g 0 x) = baseRes f g m (reduce m x) := by
    obtain ⟨z,rfl⟩ := cl_surj 0 x
    rfl
  intro y
  obtain ⟨z,hz,ez⟩ := y.property
  have hl : cl 2 z ∈ (baseRes f g 2).range :=
    Low.of_primes _ z fun t ht => hs t (by simpa using hz t ht)
  obtain ⟨x,hx⟩ := hl
  obtain ⟨a,rfl⟩ := reduce_surjective 2 x
  have h : reduce 2 (cl 0 z - baseRes f g 0 a) = 0 := by
    rw [map_sub,comp,hx,sub_eq_zero]
    rfl
  obtain ⟨b,hb⟩ := (reduce_exact 2 _).mp h
  have e := congrArg (projectCH B 0 2) hb
  rw [map_sub,projectCH_fix B (show cl 0 z ∈ degree _ 0 2 from ⟨_,hz,rfl⟩),← sq,
    map_zsmul,two_zsmul,sub_eq_iff_eq_add'] at e
  refine ⟨⟨_,red (projectCH_mem A 0 2 a)⟩,⟨_,red (projectCH_mem B 0 2 b)⟩,?_⟩
  have w := congrArg (reduce 8) e
  rw [map_add,map_add,comp,← add_assoc] at w
  exact ez.symm.trans w

theorem prime_of_not_covers (bad : ¬ Covers f g) :
    ∃ y : model (g.comp f), Order.coheight y = 2 ∧ prime 2 y ∉ (baseRes f g 2).range := by
  by_contra! h
  exact bad (covers_of_primes g h)

/-- H4.Tower.Onto f g 2 との接続。 -/
theorem covers_of_onto_two
    (onto : ∀ y : degree (model (g.comp f)) 2 2, ∃ x : degree (model f) 2 2,
      baseRes f g 2 x.val = y.val) : Covers f g := by
  apply covers_of_primes g
  intro y hy
  obtain ⟨x,hx⟩ := onto ⟨prime 2 y,_,Low.single_hom (k:=2) (by simpa using hy),rfl⟩
  exact ⟨x.val,hx⟩

#check prime_of_not_covers
#print axioms prime_of_not_covers
#print axioms covers_of_onto_two
end H4.Stacks433.TowerScalar
end
