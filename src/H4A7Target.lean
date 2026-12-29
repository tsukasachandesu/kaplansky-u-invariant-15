import H4A7Smooth

/-! # A7　底から来る射影化の Segre 作用は基底変換で一致する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A7
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

section
variable {W Y : Source p} (g : Y.Y ⟶ W.Y) [IsProper g] (e : g ≫ₘ W.f = Y.f)
    {X Z : Scheme.{0}} {a : X ⟶ Spec (.of k)} {b : Z ⟶ Spec (.of k)}
    {i : W.Y ⟶ X} {j : Y.Y ⟶ Z} {r : Z ⟶ X}
    (A : Projectivization a (W.f ≫ₘ p) i) (B : Projectivization b (Y.f ≫ₘ p) j)
    (c : Comparison A B r g)

include c in
omit [IsIntegral P] in
theorem compare_moved (d : ℕ) :
    moved g e A.space projections A.hyperplane d = baseMoment B.space projections B.hyperplane d := by
  let F := changed g e A.space
  let u := c.square.flip.isoPullback.hom
  let L := A.hyperplane.pull (pullback.snd g A.space.f)
  have := source_noetherian p Y
  have := source_noetherian _ F
  have : AlgebraicGeometry.IsNoetherian (pullback g A.space.f) := source_noetherian _ F
  have := source_noetherian _ B.space
  have eq : u ≫ₘ F.f = B.space.f ≫ₘ 𝟙 Y.Y := by
    rw [Category.comp_id]
    exact c.square.flip.isoPullback_hom_fst
  have sq : IsPullback u B.space.f F.f (𝟙 Y.Y) := .of_horiz_isIso ⟨eq⟩
  have line : Nonempty (Frames.FrameChange (frames B.hyperplane) (frames (L.pull u))) := by
    unfold L u
    rw [← Line.pull_comp,c.square.flip.isoPullback_hom_snd]
    exact c.change
  apply AddMonoidHom.ext
  intro z
  have h := A5.push_power (W:=Y) (Y:=Y) (𝟙 Y.Y) (Category.id_comp _) F B.space L B.hyperplane
    u eq line ((projections Y).source _) ((projections Y).source _) d (flatPull B.space.f 8 z)
  have bc : flatPull F.f 8 z = closedPush u 8 (flatPull B.space.f 8 z) := by
    have bc := base_change sq.flip (divisorCriterion_closed _) (divisorCriterion_closed _) 8 z
    simp only [properPush_eq_closedPush,closedPush_id] at bc
    exact bc
  erw [closedPush_id,← bc] at h
  exact h.symm

def targetMoment (Y : Source p) : ℕ → AddMonoid.End (CH Y.Y 8) :=
  letI := source_noetherian p Y
  segreT (M Y).2 ((projections Y).source _)

omit [IsIntegral P] in
theorem target_moved (d : ℕ) :
    moved g e (M W).2.space projections (M W).2.hyperplane d =
      baseMoment (M Y).2.space projections (M Y).2.hyperplane d := by
  have pb : IsPullback (𝟙 P) p p (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by
    change IsPullback (𝟙 P) p p (Spec.map (𝟙 (CommRingCat.of k)))
    rw [Spec.map_id]
    exact .of_horiz_isIso ⟨by simp⟩
  obtain ⟨a⟩ := compare_models (M W).2 (M Y).2 pb.w (by rw [Category.comp_id,e]) (matched pb)
  exact compare_moved g e _ _ a d

/-- Segre 作用の二つの引き戻しのうち、底の項は射 g の選択に依存しない。 -/
theorem target_chern :
    pulledChern g e (M W).2.space projections (M W).2.hyperplane
      (Order.height (genericPoint P)).toNat = (tangentData M projections).target Y := by
  unfold pulledChern
  simp_rw [target_moved]
  rfl

def movedSource : ℕ → AddMonoid.End (CH Y.Y 8) :=
  fun d => moved g e (M W).1.space projections (M W).1.hyperplane (W.dim + d)

theorem moved_commute (i j : ℕ) :
    Commute (movedSource M g e i) (targetMoment M Y j) := by
  have := source_noetherian p Y
  exact moment_commute (changed g e (M W).1.space) (M Y).2.space
    ((projections Y).source _) ((projections Y).source _)
    ((M W).1.hyperplane.pull (pullback.snd g (M W).1.space.f)) (M Y).2.hyperplane
    (W.dim + i) ((Order.height (genericPoint P)).toNat + j)
    (over_norm projections Y _) (over_norm projections Y _)

end
#print axioms target_chern
#print axioms moved_commute
end H4.Stacks433.A7
end
