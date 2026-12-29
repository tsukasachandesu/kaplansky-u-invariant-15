import H4SplitChartField
import H4Work10CoordinatesSplit
import H4Work10SourceComponents
import H4Work10ChernGround

/-! # 二次曲面の旗体に沿う全逆像の整性 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Kap15
open H4.Generic H4.Generic.IncidenceChart H4.LM H4.Work.T10 H4.Work.T10.Family
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 760000
local infixr:80 " ≫ₘ " => CategoryStruct.comp
variable {X Y Z : Scheme.{0}}

/-- 一般点の概型論的稠密性を平坦射で引く。有限表示性も普遍開性も不要。 -/
theorem integral_over (p : X ⟶ Y) [Flat p] [h : GeometricallyIntegral p] [IsIntegral Y] :
    IsIntegral X := by
  let j := Y.fromSpecResidueField (genericPoint Y)
  have : IsDominant j := by
    constructor
    intro y
    apply closure_mono (s:=({genericPoint Y} : Set Y)) _ (genericPoint_specializes y).mem_closure
    simp [j]
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  have : IsIntegral (pullback j p) :=
    h.geometrically_isIntegral j _ _ (IsPullback.of_hasPullback j p).flip
  let r := pullback.snd j p
  have := IsSchemeTheoreticallyDominant.isReduced r
  have hi := ((IrreducibleSpace.isIrreducible_univ _).image r r.continuous.continuousOn).closure
  rw [Set.image_univ,r.denseRange.closure_range] at hi
  have : IrreducibleSpace X := (irreducibleSpace_def _).mpr hi
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem geometric_comp (p : X ⟶ Y) (q : Y ⟶ Z) [Flat p] [GeometricallyIntegral p]
    [hq : GeometricallyIntegral q] : GeometricallyIntegral (p ≫ₘ q) := by
  constructor
  intro K _ g T f t pb
  have : IsIntegral (pullback q g) := hq.geometrically_isIntegral g _ _ (.of_hasPullback q g)
  obtain ⟨u,hu⟩ : ∃ u : T ⟶ pullback q g, IsPullback f u p (pullback.fst q g) :=
    ⟨_,pb.of_bot' (IsPullback.of_hasPullback q g)⟩
  have : Flat u := MorphismProperty.of_isPullback hu inferInstance
  have : GeometricallyIntegral u := MorphismProperty.of_isPullback hu inferInstance
  exact integral_over u

variable {F E : Type} [Field F] [Field E] {j : F →+* E} {ds : List ℕ}

theorem geometric_path [hF : CharZero F] (path : ChartPath F E j ds) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom j)) := by
  revert hF
  induction path with
  | nil K =>
    intro _
    change GeometricallyIntegral (Spec.map (𝟙 (CommRingCat.of K)))
    rw [Spec.map_id]
    constructor
    intro L _ g T f t pb
    have : IsIso t := pb.isIso_snd_of_isIso
    exact IsIntegral.of_isIso (inv t)
  | @cons K L _ _ m b hb hs p ds rest ih =>
    intro hK
    have : CharZero (Chart b) := (RingHom.charZero_iff
      (algebraMap K (Chart b)).injective).mp inferInstance
    have := ih
    have step : GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap K (Chart b)))) := by
      apply H4Coordinates.spec_geometricallyIntegral
      intro T _ _
      have := H4Coordinates.Split.chart_domain T b hb
      let e := Algebra.TensorProduct.comm K T (Chart b)
      exact e.injective.isDomain e
    change GeometricallyIntegral (Spec.map
      (CommRingCat.ofHom (algebraMap K (Chart b)) ≫ₘ CommRingCat.ofHom p))
    rw [Spec.map_comp]
    exact geometric_comp _ _

attribute [local instance] noethStage stageIntegral

theorem base_source (f : K₀ →+* F) (path : ChartPath F E j ds) (W : Source (proj f)) :
    ∃ (W' : Source (proj (j.comp f))) (u : W'.Y ⟶ W.Y),
      IsPullback u W'.f W.f (modelMap f j rfl) ∧ W'.dim = W.dim := by
  have := charZero_stage f
  have := geometric_path path
  let h := modelMap f j rfl
  let u := pullback.fst W.f h
  let v := pullback.snd W.f h
  have sq : IsPullback u v W.f h := .of_hasPullback _ _
  have pb := sq.paste_vert (model_square f j rfl)
  have : Flat u := MorphismProperty.of_isPullback pb.flip inferInstance
  have : GeometricallyIntegral u := MorphismProperty.of_isPullback pb.flip inferInstance
  have : IsIntegral (pullback W.f h) := integral_over u
  have : Smooth (v ≫ₘ proj (j.comp f)) := MorphismProperty.of_isPullback pb inferInstance
  have : QuasiCompact (v ≫ₘ proj (j.comp f)) := MorphismProperty.of_isPullback pb inferInstance
  have : IsProper v := MorphismProperty.of_isPullback sq inferInstance
  let W' : Source (proj (j.comp f)) := {
    Y := pullback W.f h
    f := v
    qp := qp_field pb W.qp }
  have := source_noetherian (proj f) W
  have := source_noetherian (proj (j.comp f)) W'
  have ht := component_height pb (genericPoint W'.Y) ⟨trivial,fun w _ h ↦
    (Specializes.antisymm h (genericPoint_specializes w)).eq⟩
  exact ⟨W',u,sq,congrArg ENat.toNat ht⟩

#print axioms geometric_path
#print axioms base_source
end H4.Stacks433.Eq10
end
