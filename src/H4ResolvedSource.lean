import H4Hironaka
import H4SpreadSource
import H4Cycles

/-!
# 命題 9 C の射影的生成元の延長

一般ファイバー上の生成元からグラフ閉包を構成し、解消する。
生成元を復元する同型と構造射の可換性を一つの引き戻し正方形で返す。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace H4.LM
open Generic

variable {k : Type} [Field k] [CharZero k] {X V P : Scheme.{0}} [IsIntegral X]

private theorem liftOverIso {Y T Z : Scheme.{0}} (π : Y ⟶ T) (u : Z ⟶ T)
    [IsIso (pullback.snd π u)] :
    ∃ v : Z ⟶ Y, IsPullback v (𝟙 Z) π u := by
  let e := (asIso (pullback.snd π u)).symm
  refine ⟨e.hom ≫ pullback.fst π u, .of_iso_pullback ⟨?_⟩ e rfl ?_⟩
  · simp [pullback.condition, e]
  · simp [e]

set_option backward.isDefEq.respectTransparency false in
theorem spreadResolved
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
    (step : BlowupPreservesQP k) (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (g : P ⟶ X) [LocallyOfFiniteType (g ≫ s)] [QuasiCompact (g ≫ s)]
    (ambient : ProjectiveAmbient (g ≫ s))
    (q : V ⟶ Spec X.functionField) (j : V ⟶ P)
    (hj : IsPullback j q g (eta X)) (a : Source q) :
    ∃ (c : Source (g ≫ s)) (v : a.Y ⟶ c.Y), IsPullback v a.f c.f j := by
  have : Flat (eta X) := flatStalk X (genericPoint X)
  have : Flat j := by rw [← hj.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion j := by rw [← hj.isoPullback_hom_fst]; infer_instance
  obtain ⟨T, r, u, hT, hr, hu, hq⟩ :=
    spreadSource (g ≫ s) q j (eta X ≫ s) (by rw [← Category.assoc, ← hj.w, Category.assoc]) a
  have hp := hu.paste_vert hj
  have : Smooth (pullback.snd (r ≫ g) (eta X)) := by
    rw [← hp.isoPullback_inv_snd]
    infer_instance
  obtain ⟨c, π, hc, _, hi⟩ := extendGraph res step s g r (hq ambient)
  have : IsIso (pullback.snd π u) := by
    rw [← hp.isoPullback_hom_fst]
    apply (isIso_comp_left_iff
      (pullbackLeftPullbackSndIso π (pullback.fst (r ≫ g) (eta X)) hp.isoPullback.hom).hom _).mp
    rw [pullbackLeftPullbackSndIso_hom_snd]
    infer_instance
  obtain ⟨v, hv⟩ := liftOverIso π u
  refine ⟨c, v, ?_⟩
  rw [hc]
  simpa only [Category.id_comp] using hv.paste_vert hu

open Generic.Cycles

set_option backward.isDefEq.respectTransparency false in
omit [CharZero k] in
theorem productSquare (s : X ⟶ Spec (.of k)) (v : V ⟶ Spec (.of k)) :
    IsPullback (incl s v) (pullback.fst (eta X ≫ s) v) (pullback.fst s v) (eta X) := by
  apply IsPullback.flip
  refine .of_iso_pullback ⟨?_⟩ (pullbackRightPullbackFstIso s v (eta X)).symm ?_
    (factorization s v).symm
  · simp [incl, slice, pullback.map]
  · simp

#print axioms spreadResolved
#print axioms productSquare
end H4.LM
end
