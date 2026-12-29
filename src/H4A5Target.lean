import H4D5Frames
import H4Work06ToddPull

/-! # A5　閉埋め込みで底の接束に由来する項を消去する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open H4.Generic.Cycles H4.Generic.Cycles.Product H4.LM H4.LM.Corrected H4.LM.Truncated
open H4.Work.T06 H4.Stacks433.Cotangent H4.Stacks433.A3
namespace H4.Stacks433.A5
local infixr:80 " ≫ₘ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {P : Scheme.{0}} [IsIntegral P]
    {p : P ⟶ Spec (.of k)} [Smooth p] (M : Models p)

omit [IsIntegral P] in
/-- 両方の超平面が一致する閉埋め込みに沿い、任意の冪を移す。
引き戻しの正方形と法直線の切断に共通の計算。 -/
theorem push_power {W Y : Source p} (j : Y.Y ⟶ W.Y) [IsClosedImmersion j]
    (hj : j ≫ₘ W.f = Y.f)
    (A : Source (W.f ≫ₘ p)) (B : Source (Y.f ≫ₘ p))
    (a : Line A.Y) (b : Line B.Y) (r : B.Y ⟶ A.Y) [IsClosedImmersion r]
    (hr : r ≫ₘ A.f = B.f ≫ₘ j)
    (hc : Nonempty (Frames.FrameChange (frames b) (frames (a.pull r))))
    (ma : PrincipalNorm A.f) (mb : PrincipalNorm B.f)
    (d : ℕ) (x : CH B.Y 8) :
    closedPush j 8 (properPush B.f (proper_criterion B mb.norm mb.curve) 8 ((c₁ B 8 b ^ d) x)) =
    properPush A.f (proper_criterion A ma.norm ma.curve) 8 ((c₁ A 8 a ^ d) (closedPush r 8 x)) := by
  have := source_noetherian p W
  have := source_noetherian p Y
  have := source_noetherian _ A
  have := source_noetherian _ B
  let da := proper_criterion A ma.norm ma.curve
  let db := proper_criterion B mb.norm mb.curve
  have comp (v : CH B.Y 8) :
      closedPush j 8 (properPush B.f db 8 v) =
      properPush A.f da 8 (closedPush r 8 v) := by
    have h : properPush (B.f ≫ₘ j) (db.comp _ _ (divisorCriterion_closed j)) 8 =
        properPush (r ≫ₘ A.f) ((divisorCriterion_closed r).comp _ _ da) 8 := by
      simp only [hr]
    rw [properPush_comp B.f j db (divisorCriterion_closed j),
      properPush_comp r A.f (divisorCriterion_closed r) da,
      properPush_eq_closedPush j,properPush_eq_closedPush r] at h
    exact DFunLike.congr_fun h v
  have qp : QuasiProjective (r ≫ₘ A.f ≫ₘ W.f ≫ₘ p) := by
    rw [← Category.assoc,hr,Category.assoc,← Category.assoc j,hj]
    exact B.qp
  have line : c₁ B 8 b = Work.T06.first (a.pull r) qp 8 := by
    obtain ⟨h⟩ := hc
    apply ext_prime
    intro x
    unfold c₁ Work.T06.first
    rw [Work.T04.first_prime,Work.T04.first_prime]
    exact (Frames.firstPrime_invariant _ h 8 x).symm
  have pow (t : ℕ) (x : CH B.Y 8) :
      closedPush r 8 ((c₁ B 8 b ^ t) x) =
        (c₁ A 8 a ^ t) (closedPush r 8 x) := by
    rw [line]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ',pow_succ']
      exact (first_closed a A.qp 8 r qp _).trans
        (congrArg (c₁ A 8 a) ih)
  rw [comp,pow]

section
variable {W Y : Source p} (j : Y.Y ⟶ W.Y) [IsClosedImmersion j]
    (A : Projectivization p (W.f ≫ₘ p) W.f) (B : Projectivization p (Y.f ≫ₘ p) Y.f)
    (C : Comparison A B (𝟙 P) j)

include C in
theorem target_moment (ma : PrincipalNorm A.space.f) (mb : PrincipalNorm B.space.f)
    (d : ℕ) (z : CH Y.Y 8) :
    letI := source_noetherian p W
    letI := source_noetherian p Y
    closedPush j 8 (moment B.space mb B.hyperplane d z) =
      moment A.space ma A.hyperplane d (closedPush j 8 z) := by
  have := source_noetherian p W
  have := source_noetherian p Y
  have := source_noetherian _ A.space
  have := source_noetherian _ B.space
  have : IsClosedImmersion C.r := MorphismProperty.of_isPullback C.square.flip inferInstance
  have bc : flatPull A.space.f 8 (closedPush j 8 z) =
      closedPush C.r 8 (flatPull B.space.f 8 z) := by
    simpa only [properPush_eq_closedPush] using
      base_change C.square.flip (divisorCriterion_closed j) (divisorCriterion_closed C.r) 8 z
  have hj : j ≫ₘ W.f = Y.f := by rw [← C.comm,Category.comp_id]
  have e := push_power (W:=W) (Y:=Y) j hj A.space B.space A.hyperplane B.hyperplane
    C.r C.proj_eq C.change ma mb d (flatPull B.space.f 8 z)
  rw [← bc] at e
  exact e

theorem target_push (hj : j ≫ₘ W.f = Y.f) (n : ℕ) (z : CH Y.Y 8) :
    closedPush j 8 ((tangentData M projections).target Y n z) =
      (tangentData M projections).target W n (closedPush j 8 z) := by
  have pb : IsPullback (𝟙 P) p p (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by
    change IsPullback (𝟙 P) p p (Spec.map (𝟙 (CommRingCat.of k)))
    rw [Spec.map_id]
    exact .of_horiz_isIso ⟨by simp⟩
  obtain ⟨c⟩ := compare_models (M W).2 (M Y).2 pb.w (by rw [Category.comp_id,hj]) (matched pb)
  have := source_noetherian p W
  have := source_noetherian p Y
  change closedPush j 8 (chernT (M Y).2 ((projections Y).source _) n z) =
    chernT (M W).2 ((projections W).source _) n (closedPush j 8 z)
  unfold chernT
  apply Todd.virtual_natural
  · intro d x
    exact map_zero _
  · intro d x
    exact target_moment j _ _ c _ _ _ x

end
#print axioms target_push
end H4.Stacks433.A5
end
