import H4Work05Span

/-!
# 一般ファイバー上の六枠の正余次元 Chow 群

X₆ → Gr に沿って入射束を引き戻す。一般ファイバーの各類を
階数 99 の束へ閉包してから X₆ の消滅を使う。Chern 作用の自然性は不要。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05.OnFiber
open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected H4.LM.IAS
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

abbrev P := Gr.fiber
abbrev toGr : P ⟶ scheme := inclusion Gr.π ≫ atlas.bundle
abbrev fieldMap : P ⟶ Spec (.of Symmetric.F) := genericMap Gr.π

variable {X Y Z : Scheme.{0}}

theorem rank_change {q : Z ⟶ X} {n : ℕ} (h : Rank q n) (f : Y ⟶ X) :
    Rank (pullback.fst f q) n := by
  intro K _ a
  obtain ⟨e⟩ := h K (a ≫ f)
  exact ⟨pullbackRightPullbackFstIso f q a ≪≫ e⟩

/-- 入射束を任意の Gr 上の空間に移してから一般ファイバーを取る。 -/
theorem base_onto [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    {f : X ⟶ scheme} [LocallyOfFiniteType f] {a : Y ⟶ X} {b : Y ⟶ P}
    (sq : IsPullback a b f toGr) (d : ℕ) (hv : degree X 0 d = ⊥) :
    degree Y 0 d = ⊥ := by
  let q := pullback.fst f atlas.bundle
  have hq : Rank q 99 := rank_change atlas.rank f
  have : AlgebraicGeometry.IsNoetherian (pullback f atlas.bundle) := noeth q
  have := hq.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q
  have outer : IsPullback a b f (inclusion Gr.π ≫ atlas.bundle) := sq
  obtain ⟨j,hj⟩ : ∃ j : Y ⟶ pullback f atlas.bundle,
      IsPullback j b (pullback.snd f atlas.bundle) (inclusion Gr.π) :=
    ⟨_,outer.of_right' (IsPullback.of_hasPullback f atlas.bundle)⟩
  have : Flat j := MorphismProperty.of_isPullback hj.flip inferInstance
  have : IsPreimmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  have onto := toFiber_onto hq j (graded_of_finiteType (q ≫ f ≫ structureMap)) d
  rw [hv,AddSubgroup.map_bot] at onto
  exact le_bot_iff.mp onto

/-- Xᵣ ×_Gr P と各段での Chow の引き戻し。 -/
structure StageOver {n : ℕ} (a : Level n) where
  Y : Scheme.{0}
  map : Y ⟶ a.X
  down : Y ⟶ P
  square : IsPullback map down a.s.π toGr
  [integral : IsIntegral Y]
  [noetherian : AlgebraicGeometry.IsNoetherian Y]
  [flat : Flat down]
  [finiteType : LocallyOfFiniteType down]
  ρ : CH P 0 →+ CH Y 0
  pulls : Pulls down ρ

attribute [instance] StageOver.integral StageOver.noetherian StageOver.flat StageOver.finiteType

def firstStage : StageOver start where
  Y := P
  map := toGr
  down := 𝟙 P
  square := IsPullback.of_id_snd
  noetherian := noeth fieldMap
  ρ := AddMonoidHom.id _
  pulls := fun z => ⟨z,rfl,fun _ h => h,rfl⟩

theorem last_zero (z : StageOver (level 6 le_rfl)) (d : ℕ) (hd : 0 < d) :
    degree z.Y 0 d = ⊥ :=
  base_onto z.square d (terminal_zero 0 d hd)

#print axioms last_zero
end H4.Work.T05.OnFiber
end
