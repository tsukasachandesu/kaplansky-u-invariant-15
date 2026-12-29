import H4Work05SpanVector
import H4SeedFiber

/-! # 普遍部分束から六段の幾何と Chow 群の引き戻しを構成する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
open H4.Generic.IncidenceChart H4.Generic.IncidenceChart.Gr
open H4.Generic.Cycles H4.Generic.Cycles.Frame H4.Generic.Cycles.Diagonal
namespace H4.Work.T05
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Product Low H4.Generic.Cycles.Flag H4.LM.Corrected

variable {X E : Scheme.{0}} {s : Diagonal.Stage X scheme} {i : I}
  {q : E ⟶ X} {ρ : CH scheme 0 →+ CH X 0}

abbrev ambient (s : Diagonal.Stage X scheme) := pullback s.π Taut.bundle
abbrev project (s : Diagonal.Stage X scheme) : ambient s ⟶ X := pullback.fst s.π Taut.bundle

theorem ambient_rank (s : Diagonal.Stage X scheme) (i : I) (hi : i.val < 6) :
    Rank (project s) (i.val + codim i) := by
  rw [Diagonal.codim,if_pos hi,Nat.add_sub_of_le hi.le]
  intro K _ a
  obtain ⟨e⟩ := Taut.rank K (a ≫ s.π)
  exact ⟨pullbackRightPullbackFstIso s.π Taut.bundle a ≪≫ e⟩

theorem choice_coordinates (h : Prefix s i.val) :
    ∃ c : Choice s i (project s), c.v = Taut.read (pullback.snd s.π Taut.bundle) := by
  let b := pullback.snd s.π Taut.bundle
  have e : (project s ≫ s.π) = (b ≫ Taut.bundle) := pullback.condition
  refine makeChoice_spec h (project s) (Taut.read b) ?_ ?_
  · intro Z a
    rw [Category.assoc,e,← Category.assoc,← Taut.read_comp]
    exact Taut.mem _
  · intro Z f w hw
    obtain ⟨g,⟨hg,he⟩,un⟩ := Taut.represents _ _ hw
    refine ⟨pullback.lift f g hg.symm,⟨pullback.lift_fst _ _ _,?_⟩,?_⟩
    · rw [← Taut.read_comp,show (pullback.lift f g hg.symm ≫ b) = g from pullback.lift_snd ..,he]
    · rintro k ⟨hk,hv⟩
      apply pullback.hom_ext
      · exact hk.trans (pullback.lift_fst ..).symm
      · refine (un (k ≫ b) ⟨?_,(Taut.read_comp b k).trans hv⟩).trans (pullback.lift_snd ..).symm
        rw [Category.assoc,← e,← Category.assoc,hk]

/-- 射影閉包と同じ普遍ベクトルで従属な列を埋め込む。 -/
def standardChoice (h : Prefix s i.val) : Choice s i (project s) :=
  (choice_coordinates (i:=i) h).choose

theorem standardChoice_read (h : Prefix s i.val) :
    (standardChoice (i:=i) h).v = Taut.read (pullback.snd s.π Taut.bundle) :=
  (choice_coordinates (i:=i) h).choose_spec

theorem choice_exists (h : Prefix s i.val) : Nonempty (Choice s i (project s)) :=
  ⟨standardChoice h⟩

theorem flat_small (J : Type) (x : X ⟶ base) : Flat (𝔸(J; X) ↘ X) := by
  apply MorphismProperty.of_isPullback (P:=@Flat) (AffineSpace.isPullback_map (n:=J) x)
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat) (AffineSpace.SpecIso J (.of ℚ)).inv,
    AffineSpace.SpecIso_inv_over]
  exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

section
variable [Flat q] [LocallyOfFinitePresentation q]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian E]

variable [IsIntegral X] (r : Choice s i q)

include r in
theorem in_complement (x : X ⟶ base) [LocallyOfFiniteType x]
    (he : Rank q (i.val + codim i))
    [∀ y, IrreducibleSpace (q.fiber y)] (y : X) :
    liftPoint q y ∈ Set.range r.complement.ι := by
  let w := (𝔸(Fin i.val; X) ↘ X)
  have := flat_small (Fin i.val) x
  have : AlgebraicGeometry.IsNoetherian (Small i X) := noeth w
  have hb := VectorSpaceStep.small_rank i X
  have := he.integral
  have := hb.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian q
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian w
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (finite_height X y)
  have e := lift_dim q (conditions_of_geometricallyReduced q)
    (graded_of_finiteType (q ≫ x)) hd.symm
  have g := lift_dim w (conditions_of_geometricallyReduced w)
    (graded_of_finiteType (w ≫ x)) hd.symm
  rw [Scheme.Opens.range_ι]
  change liftPoint q y ∉ Set.range r.b
  rintro ⟨t,ht⟩
  have le : t ≤ liftPoint w y := (le_lift w t y).mpr (by
    change (𝔸(Fin i.val; X) ↘ X) t ≤ y
    rw [← r.project,Scheme.Hom.comp_apply,ht,projection])
  have lim := Order.coheight_anti le
  rw [g] at lim
  rw [← ht,he.shift x hb r.b] at e
  have low : (d : ℕ∞) + (codim i : ℕ∞) ≤ d :=
    (add_le_add_left lim _).trans e.le
  rw [← Nat.cast_add] at low
  have : d + codim i ≤ d := by exact_mod_cast low
  exact (Nat.not_lt_of_ge this) (Nat.lt_add_of_pos_right (codim_pos i))

include r in
theorem step_pulls (x : X ⟶ base) [LocallyOfFiniteType x]
    (he : Rank q (i.val + codim i)) (a : Pulls s.π ρ) :
    Pulls r.next.π ((openChow r.complement.ι 0).comp (he.pull.comp ρ)) := by
  have := he.integral
  intro z
  obtain ⟨y,hy,ly,ey⟩ := a z
  obtain ⟨w,hw⟩ := in_complement r x he y
  let j := r.complement.ι
  have pi (b : r.complement) : r.next.π b = s.π (q (j b)) := rfl
  refine ⟨w,?_,?_,?_⟩
  · rw [pi,show j w = _ from hw,projection,hy]
  · intro t ht
    rw [pi] at ht
    apply j.isEmbedding.toIsInducing.specializes_iff.mp
    rw [show j w = _ from hw]
    exact (le_lift q _ _).mpr (ly _ ht)
  · rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ey]
    have ep : he.pull (prime 0 y) = prime 0 (liftPoint q y) :=
      pull_prime q (conditions_of_geometricallyReduced q) y
    rw [ep,← hw,openChow_prime]

end

/-- 各段のスキーム、既選の列と、素サイクル上の制限。 -/
structure Level (n : ℕ) where
  X : Scheme.{0}
  s : Diagonal.Stage X scheme
  [integral : IsIntegral X]
  [noetherian : AlgebraicGeometry.IsNoetherian X]
  [flat : Flat s.π]
  [finiteType : LocallyOfFiniteType s.π]
  good : Prefix s n
  ρ : CH scheme 0 →+ CH X 0
  pulls : Pulls s.π ρ

attribute [instance] Level.integral Level.noetherian Level.flat Level.finiteType

def start : Level 0 where
  X := scheme
  s := ⟨𝟙 scheme,0,0⟩
  good := by
    refine ⟨by intros; omega,by intro Y f k hk; omega,?_⟩
    intro Y g A _
    exact ⟨g,⟨Category.comp_id _,by intros; omega⟩,fun f hf => (Category.comp_id f).symm.trans hf.1⟩
  ρ := AddMonoidHom.id _
  pulls := fun z => ⟨z,rfl,fun _ h => h,rfl⟩

instance ambientNoeth [AlgebraicGeometry.IsNoetherian X] (s : Diagonal.Stage X scheme) :
    AlgebraicGeometry.IsNoetherian (ambient s) := noeth (project s)

def step (i : I) (hi : i.val < 6) (a : Level i.val) : Level (i.val+1) := by
  let l := standardChoice (i:=i) a.good
  have he := ambient_rank a.s i hi
  have := he.integral
  have := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (project a.s)
  let x := a.s.π ≫ structureMap
  have : Nonempty l.complement.toScheme := by
    obtain ⟨y,_⟩ := in_complement l x he (genericPoint a.X)
    exact ⟨y⟩
  exact {
    X := l.complement.toScheme
    s := l.next
    integral := isIntegral_of_isOpenImmersion l.complement.ι
    noetherian := noeth l.complement.ι
    flat := inferInstanceAs (Flat ((l.complement.ι ≫ project a.s) ≫ a.s.π))
    finiteType := inferInstanceAs (LocallyOfFiniteType ((l.complement.ι ≫ project a.s) ≫ a.s.π))
    good := l.advance hi a.good
    ρ := (openChow l.complement.ι 0).comp (he.pull.comp a.ρ)
    pulls := step_pulls l x he a.pulls }

def level : (n : ℕ) → n ≤ 6 → Level n
  | 0, _ => start
  | n+1, h => step ⟨n,by omega⟩ h (level n (by omega))

theorem terminal :
    ∃ e : (level 6 le_rfl).X ≅ Stiefel, (e.hom ≫ plane) = (level 6 le_rfl).s.π ∧
      values (e.hom ≫ full.ι) = first (level 6 le_rfl).s.G :=
  (level 6 le_rfl).good.terminal

#print axioms step
#print axioms terminal
end H4.Work.T05
end
