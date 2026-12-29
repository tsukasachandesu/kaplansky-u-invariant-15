import H4OpenHeight
import H4GenericResolution
import ResolutionCharZero.StatementExtra
import ResolutionCharZero.ForMathlib.RegularLocalRing

/-!
# IAS の標数零の強い解消から H4 のモデルへ

ここでは配布元の定理の型を直接使う。証明本体を適用するのは H4HironakaIAS。
一般ファイバー上の同型は準射影性の仮定を必要としない。
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace H4.LM

variable {k : Type} [Field k] {X T Y : Scheme.{0}}

/-- 滑らかな軌跡の逆像の稠密性から既約性を、IAS の SNC 条件の
局所環の正則性から被約性を得る。 -/
theorem integralTop [CharZero k] (R : Hironaka.ResolutionRule.{0})
    (hR : Hironaka.IsResolutionRule R) (q : T ⟶ Spec (.of k))
    [IsIntegral T] [LocallyOfFiniteType q] [QuasiCompact q] :
    IsIntegral (R k T q).top := by
  let b := R k T q
  obtain ⟨_, _, hi, hd, _, hsnc⟩ := hR k T q
  let W := b.topMap ⁻¹ᵁ q.smoothLocus
  have : IsIso (b.topMap ∣_ q.smoothLocus) := hi
  have : Nonempty W := ⟨inv (b.topMap ∣_ q.smoothLocus)
    (⟨genericPoint T, q.genericPoint_mem_smoothLocus_of_perfectField⟩ : q.smoothLocus)⟩
  have : IsIntegral W.toScheme :=
    isIntegral_of_isOpenImmersion ((b.topMap ∣_ q.smoothLocus) ≫ q.smoothLocus.ι)
  have hirr : IrreducibleSpace b.top := by
    have h := ((irreducibleSpace_def W.toScheme).mp inferInstance).image
      W.ι W.ι.continuous.continuousOn
    rw [Set.top_eq_univ, Set.image_univ, W.range_ι] at h
    apply (irreducibleSpace_def _).mpr
    rw [Set.top_eq_univ, ← (show Dense (W : Set b.top) from hd).closure_eq]
    exact h.closure
  have : ∀ y : b.top, _root_.IsReduced (b.top.presheaf.stalk y) := by
    intro y
    have : IsRegularLocalRing (b.top.presheaf.stalk y) := (hsnc y).1
    have := IsRegularLocalRing.isDomain (b.top.presheaf.stalk y)
    infer_instance
  have : AlgebraicGeometry.IsReduced b.top := isReduced_of_isReduced_stalk b.top
  exact isIntegral_of_irreducibleSpace_of_isReduced b.top

/-- 一般ファイバーが滑らかな整な閉包を解消する。基底上の滑らかさは
一般ファイバーにのみ要求する。 -/
theorem resolveGenericFiber [CharZero k] [IsIntegral X] [IsIntegral T]
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (f : T ⟶ X)
    [LocallyOfFiniteType (f ≫ s)] [QuasiCompact (f ≫ s)]
    [Smooth (pullback.snd f (Generic.eta X))] :
    ∃ b : Hironaka.BlowupSeq T, IsIntegral b.top ∧ Smooth (b.topMap ≫ f ≫ s) ∧
      IsProper b.topMap ∧ IsIso (pullback.snd b.topMap (pullback.fst f (Generic.eta X))) := by
  obtain ⟨R, hR, -⟩ := res
  obtain ⟨hs, hp, hi, -⟩ := hR k T (f ≫ s)
  exact ⟨_, integralTop R hR (f ≫ s), hs, hp, Generic.isIso_on_genericFiber s f _⟩

/-- H4 の射影空間の規約で必要な、ブローアップ一回の準射影性。 -/
def BlowupPreservesQP (k : Type) [Field k] : Prop :=
  ∀ {T Y : Scheme.{0}} (q : T ⟶ Spec (.of k)) (π : Y ⟶ T) (I : T.IdealSheafData),
    Desingularization.Blowup.IsBlowupAlongIdealSheaf π I →
    QuasiProjective q → QuasiProjective (π ≫ q)

private theorem qpCompImmersion (q : T ⟶ Spec (.of k)) (i : Y ⟶ T)
    [IsImmersion i] (hq : QuasiProjective q) : QuasiProjective (i ≫ q) := by
  obtain ⟨n, j, hj, he⟩ := hq
  exact ⟨n, i ≫ j, inferInstance, by rw [Category.assoc, he]⟩

theorem quasiProjectiveTop (step : BlowupPreservesQP k) (q : T ⟶ Spec (.of k))
    (hq : QuasiProjective q) (b : Hironaka.BlowupSeq T) :
    QuasiProjective (b.topMap ≫ q) := by
  suffices ∀ i, i ≤ b.length → QuasiProjective (b.structMap i ≫ q) from
    this b.length le_rfl
  intro i hi
  induction i with
  | zero =>
    have e : b.structMap 0 = b.isoZero.hom := by
      unfold Hironaka.BlowupSeq.structMap Hironaka.BlowupSeq.down
      rw [show (homOfLE (Nat.zero_le 0)).op = 𝟙 _ from Subsingleton.elim _ _,
        b.tower.map_id, Category.id_comp]
    rw [e]
    exact qpCompImmersion q _ hq
  | succ i ih =>
    rw [← b.structMap_down (Nat.le_succ i), Category.assoc]
    exact step _ _ _ (b.isBlowup i hi) (ih (Nat.le_of_succ_le hi))

/-- P = X × V とし、r は射影的グラフ閉包から P への射。
解消した生成元の射影性は既存の Source.projective から従う。 -/
theorem extendGraph [CharZero k] {P : Scheme.{0}} [IsIntegral X] [IsIntegral T]
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
    (step : BlowupPreservesQP k) (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (g : P ⟶ X) (r : T ⟶ P) [IsProper r]
    [LocallyOfFiniteType (g ≫ s)] [QuasiCompact (g ≫ s)]
    (hq : QuasiProjective (r ≫ g ≫ s))
    [Smooth (pullback.snd (r ≫ g) (Generic.eta X))] :
    ∃ (a : Source (g ≫ s)) (π : a.Y ⟶ T), a.f = π ≫ r ∧ IsProper π ∧
      IsIso (pullback.snd π (pullback.fst (r ≫ g) (Generic.eta X))) := by
  have : LocallyOfFiniteType ((r ≫ g) ≫ s) := by rw [Category.assoc]; infer_instance
  have : QuasiCompact ((r ≫ g) ≫ s) := by rw [Category.assoc]; infer_instance
  obtain ⟨b, hb, hs, hp, hi⟩ := resolveGenericFiber res s (r ≫ g)
  let a : Source (g ≫ s) := {
    Y := b.top, f := b.topMap ≫ r
    smooth := by simpa only [Category.assoc] using hs
    qp := by rw [Category.assoc]; exact quasiProjectiveTop step _ hq b }
  exact ⟨a, b.topMap, rfl, hp, hi⟩

/-- 準射影的な標的に対して既存の比較用モデルを構成する。 -/
def resolutionOfHironaka [CharZero k]
    (res : Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim.{0})
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (qp : QuasiProjective p) (step : BlowupPreservesQP k) :
    Resolution p := by
  refine resolutionOfSmoothModels p (smoothModelsOfSmoothLocus p ?_) (openHeight p)
  intro T i _ _
  obtain ⟨R, hR, -⟩ := res
  obtain ⟨hs, hp, he, -⟩ := hR k T (i ≫ p)
  exact ⟨_, _, integralTop R hR (i ≫ p), hs, hp, he,
    quasiProjectiveTop step _ (qpCompImmersion p i qp) _⟩

#print axioms integralTop
#print axioms resolveGenericFiber
#print axioms extendGraph
#print axioms resolutionOfHironaka

end H4.LM
end
