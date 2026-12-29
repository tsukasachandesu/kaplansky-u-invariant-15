import H4OpenChow
import H4DivisorGeneration

/-!
# 余次元 2 の二重切断と X₀ = 1 のアフィン二次超曲面

全ての体拡大上で、射影側の生成とアフィン側の消滅を比較する。
境界での計算には余次元 1 の生成を使う。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace Kap15.H4Coordinates.Cuts
open QuadricCycle.Chart H4.Generic.Cycles H4.Generic.Cycles.Product
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {F E : Type} [Field F] [Field E] {m : ℕ}
  (a : Fin (m+5) → F) (g : Spec (.of E) ⟶ Spec (.of F))

/-- 射影上の開部分の、拡大後の体上での直接の座標表示。 -/
abbrev firstAffine (b : Fin (m+5) → F) : Scheme.{0} :=
  Spec (.of (RingOf b firstForm))

def firstChart : firstAffine (extForm a g) ⟶ pullback g (projectBase a) := by
  let := (Spec.preimage g).hom.toAlgebra
  exact Spec.map (CommRingCat.ofHom (firstBaseChange a E).toRingHom) ≫ₛ
    (pullbackSpecIso F E (RingOf a firstForm)).inv ≫ₛ
    pullback.map _ _ g (projectBase a) (𝟙 _) (into_projective a firstForm) (𝟙 _)
      (by rw [Category.comp_id,Category.id_comp]; exact Spec.map_preimage g)
      (by rw [Category.comp_id,chart_over_base]; rfl)

theorem firstIso [Algebra F E] :
    IsIso (Spec.map (CommRingCat.ofHom
      (R := E ⊗[F] RingOf a firstForm) (S := RingOf (algebraMap F E ∘ a) firstForm)
      (firstBaseChange a E).toRingHom)) := by
  let f : CommRingCat.of (E ⊗[F] RingOf a firstForm) ⟶
      CommRingCat.of (RingOf (algebraMap F E ∘ a) firstForm) :=
    CommRingCat.ofHom (firstBaseChange a E).toRingHom
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr (firstBaseChange a E).bijective
  change IsIso (Spec.map f)
  infer_instance

local instance firstSliceOpen : IsOpenImmersion (into_projective a firstForm) := by
  rw [← sliceIso_ι]
  infer_instance

instance firstChart_open : IsOpenImmersion (firstChart a g) := by
  let := (Spec.preimage g).hom.toAlgebra
  have := firstIso (E := E) a
  unfold firstChart
  infer_instance

theorem firstChart_range (y : ↥(pullback g (projectBase a))) :
    y ∈ Set.range (firstChart a g) ↔ pullback.snd g (projectBase a) y ∈ firstOpen a := by
  let := (Spec.preimage g).hom.toAlgebra
  have := firstIso (E := E) a
  change y ∈ (firstChart a g).opensRange ↔ _
  unfold firstChart
  rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Hom.opensRange_comp_of_isIso,range_map,
    slice_range]
  rfl

variable [CharZero F] (ha : ∀ i, a i ≠ 0)

theorem double_boundary : pullback.snd g (projectBase a) (doubleCut a g ha) ∉ firstOpen a := by
  unfold doubleCut
  rw [first_mem]
  apply not_not.mpr
  change cut (tail (extForm a g)) (cut (extForm a g) (x (extForm a g) 0)) = 0
  rw [cut_zero,map_zero]

def AffineTwoZeroAt (m : ℤ) (Y : Scheme.{0}) : Prop :=
  ∀ t : Y, Order.coheight t = 2 → prime m t = 0

abbrev AffineTwoZero := AffineTwoZeroAt 0

theorem AffineTwoZero.at_coeff {T : Scheme.{0}} (h : AffineTwoZero T) (m : ℤ) :
    AffineTwoZeroAt m T := by
  intro t ht
  change reduce m (prime 0 t) = 0
  rw [h t ht,map_zero]

theorem affine_of_spans (h : Spans 2 (doubleCut a g ha)) :
    AffineTwoZero (firstAffine (extForm a g)) := by
  intro t ht
  obtain ⟨n,e⟩ := h (firstChart a g t) (by rw [coheight_eq_of_isOpenImmersion]; exact ht)
  have hb := mt (firstChart_range a g _).mp (double_boundary a g ha)
  have eq := congrArg (Low.openChow (firstChart a g) 0) e
  rw [Low.openChow_prime,map_zsmul,Low.openChow_boundary _ _ hb,smul_zero] at eq
  exact eq

/-- 余次元 2 のうち、開集合で消える部分は境界の素サイクルで生成される。 -/
theorem spans_of_affine_at {r : ℤ}
    (bound : ∀ y : ↥(pullback g (projectBase a)), Order.coheight y = 2 →
      pullback.snd g (projectBase a) y ∉ firstOpen a →
      ∃ n : ℤ, prime 0 y = n • prime 0 (doubleCut a g ha))
    (h : AffineTwoZeroAt r (firstAffine (extForm a g))) :
    ∀ y : ↥(pullback g (projectBase a)), Order.coheight y = 2 →
      ∃ n : ℤ, prime r y = n • prime r (doubleCut a g ha) := by
  have := projectBase_geometricallyIntegral a ha
  have := GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst g (projectBase a))
  have := Kap15.LowFlag.proper a
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst g (projectBase a))
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.fst g (projectBase a))
  have : AlgebraicGeometry.IsNoetherian (pullback g (projectBase a)) := ⟨⟩
  intro y hy
  have gY := Low.graded_of_finiteType (pullback.fst g (projectBase a))
  have e := Low.prime_mem_of_open (firstChart a g) gY
    (AddSubgroup.zmultiples (prime r (doubleCut a g ha))) (by
      intro z hz he
      obtain ⟨n,hn⟩ := bound z hz (mt (firstChart_range a g z).mpr he)
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n,?_⟩
      change n • reduce r (prime 0 (doubleCut a g ha)) = reduce r (prime 0 z)
      rw [hn,map_zsmul]) h y hy
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp e
  exact ⟨n,hn.symm⟩

theorem spans_of_affine
    (bound : ∀ y : ↥(pullback g (projectBase a)), Order.coheight y = 2 →
      pullback.snd g (projectBase a) y ∉ firstOpen a →
      ∃ n : ℤ, prime 0 y = n • prime 0 (doubleCut a g ha))
    (h : AffineTwoZero (firstAffine (extForm a g))) : Spans 2 (doubleCut a g ha) :=
  spans_of_affine_at a g ha bound h

#print axioms affine_of_spans
#print axioms spans_of_affine
end Kap15.H4Coordinates.Cuts
end
