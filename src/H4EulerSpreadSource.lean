import H4HironakaIAS
import H4Segre

/-!
# 平坦な前埋め込みを通る生成元の延長

標的全体にパラメータ射がなくても、一般点からの射に沿って延長できる。
グラフ閉包の滑らかな軌跡が与えた源を含むことを茎で確認する。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM
local infixr:80 " ≫ₘ " => CategoryStruct.comp
namespace H4.Stacks433.EulerGeometry.Spread
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
variable {k K : Type} [Field k] [Field K] {X Y T P V : Scheme.{0}}

theorem along (f : T ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (u : Y ⟶ T) [IsPreimmersion u] [Flat u]
    (v : Y ⟶ Spec (.of K)) [Smooth v]
    (a : Spec (.of K) ⟶ X) [IsPreimmersion a] [Flat a]
    (s : X ⟶ Spec (.of k)) [Smooth s]
    (e : u ≫ₘ f = v ≫ₘ a ≫ₘ s) (x : Y) : u x ∈ f.smoothLocus := by
  have : IsIso (u.stalkMap x) := stalkIso _ _
  rw [Scheme.Hom.mem_smoothLocus,← RingHom.FormallySmooth.respectsIso.cancel_right_isIso
    _ (u.stalkMap x),← CommRingCat.hom_comp,← Scheme.Hom.stalkMap_comp]
  change ((u ≫ₘ f).stalkMap x).hom.FormallySmooth
  rw [e,Scheme.Hom.stalkMap_comp,CommRingCat.hom_comp]
  apply RingHom.FormallySmooth.comp
  · rw [Scheme.Hom.stalkMap_comp,CommRingCat.hom_comp]
    apply RingHom.FormallySmooth.comp
    · rw [← Scheme.Hom.mem_smoothLocus,Scheme.Hom.smoothLocus_eq_top]
      trivial
    exact RingHom.FormallySmooth.of_bijective
      ((ConcreteCategory.isIso_iff_bijective _).mp (stalkIso a _))
  rw [← Scheme.Hom.mem_smoothLocus,Scheme.Hom.smoothLocus_eq_top]
  trivial

theorem lifted (π : X ⟶ T) (u : Y ⟶ T) [IsIso (pullback.snd π u)] :
    ∃ v : Y ⟶ X, IsPullback v (𝟙 Y) π u := by
  let e := (asIso (pullback.snd π u)).symm
  refine ⟨e.hom ≫ₘ pullback.fst π u, .of_iso_pullback ⟨?_⟩ e rfl ?_⟩
  · simp [pullback.condition,e]
  simp [e]

variable [CharZero k]

theorem source (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (hp : QuasiProjective p) (q : V ⟶ Spec (.of K))
    (j : V ⟶ P) [Flat j] [IsPreimmersion j]
    (a : Spec (.of K) ⟶ X) [Flat a] [IsPreimmersion a]
    (s : X ⟶ Spec (.of k)) [Smooth s] (w : q ≫ₘ a ≫ₘ s = j ≫ₘ p) (A : Source q) :
    ∃ (C : Source p) (u : A.Y ⟶ C.Y), IsPullback u A.f C.f j := by
  obtain ⟨Z,r,l,hZ,hr,hl,hq⟩ := spreadSource p q j (a ≫ₘ s) w A
  have : Flat l := by rw [← hl.isoPullback_hom_fst]; infer_instance
  have : IsPreimmersion l := by rw [← hl.isoPullback_hom_fst]; infer_instance
  obtain ⟨R,hR,_⟩ := Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds.{0}
  obtain ⟨hs,hpr,hi,_⟩ := hR k Z (r ≫ₘ p)
  let b := R k Z (r ≫ₘ p)
  have : IsIntegral b.top := integralTop R hR (r ≫ₘ p)
  have : IsIso (pullback.snd b.topMap l) := by
    apply isIso_over_open b.topMap (r ≫ₘ p).smoothLocus
    apply along (r ≫ₘ p) l (A.f ≫ₘ q) a s
    rw [hl.w_assoc,Category.assoc,w]
  let C : Source p := {
    Y := b.top, f := b.topMap ≫ₘ r
    smooth := by rw [Category.assoc]; exact hs
    qp := by
      rw [Category.assoc]
      exact quasiProjectiveTop (blowupPreservesQP k) _ (hq (projectiveAmbient_of_qp p hp)) b }
  obtain ⟨u,hu⟩ := lifted b.topMap l
  refine ⟨C,u,?_⟩
  simpa only [Category.id_comp] using hu.paste_vert hl

#print axioms source

end H4.Stacks433.EulerGeometry.Spread
end
