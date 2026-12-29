import H4SeedMinor

/-!
# 基底を選ぶ各段での素サイクルの引き戻し

各ファイバーの一般点は従属な列の閉部分束に入らない。
合成した写像の素サイクルへの作用もファイバーの一般点で計算する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
namespace H4.Generic.Cycles.Diagonal
open H4.Generic.Cycles.Frame H4.Generic.Cycles.Flag Product Low H4.LM.Corrected
set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {P X Y E : Scheme.{0}} {p : P ⟶ Spec (.of K₀)} {D : Planes p}
  {s : Stage X P} {i : I} {q : E ⟶ X} {ρ : CH P 0 →+ CH X 0}

def Pulls (f : X ⟶ P) (ρ : CH P 0 →+ CH X 0) : Prop :=
  ∀ z : P, ∃ y : X, f y = z ∧ (∀ t : X, f t ≤ z → t ≤ y) ∧ ρ (prime 0 z) = prime 0 y

theorem noeth {A B : Scheme.{0}} [AlgebraicGeometry.IsNoetherian B] (f : A ⟶ B)
    [LocallyOfFiniteType f] [QuasiCompact f] : AlgebraicGeometry.IsNoetherian A := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨⟩

variable [Flat q] [LocallyOfFinitePresentation q]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian E]

theorem pulls_rank {n : ℕ} (h : Rank q n) : Pulls q h.pull := by
  have := h.integral
  exact fun z => ⟨liftPoint q z,projection q z,fun t => (le_lift q t z).mpr,
    pull_prime q (conditions_of_geometricallyReduced q) z⟩

variable [IsIntegral X] (r : VectorSpaceStep D s i q)

include r in
theorem in_open (x : X ⟶ Spec (.of K₀)) [LocallyOfFiniteType x]
    (he : Rank q (i.val + codim i))
    [∀ y, IrreducibleSpace (q.fiber y)] (y : X) :
    liftPoint q y ∈ Set.range r.complement.ι := by
  let w := (𝔸(Fin i.val; X) ↘ X)
  have := flat_free (Fin i.val) x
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
theorem pulls_next (x : X ⟶ Spec (.of K₀)) [LocallyOfFiniteType x]
    (he : Rank q (i.val + codim i)) (a : Pulls s.π ρ) :
    Pulls r.selection.next.π ((openChow r.complement.ι 0).comp (he.pull.comp ρ)) := by
  have := he.integral
  intro z
  obtain ⟨y,hy,ly,ey⟩ := a z
  obtain ⟨w,hw⟩ := in_open r x he y
  let j := r.complement.ι
  have pi (b : r.complement) : r.selection.next.π b = s.π (q (j b)) := rfl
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

#print axioms pulls_next
end H4.Generic.Cycles.Diagonal
end
