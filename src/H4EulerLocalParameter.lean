import ResolutionCharZero.ForMathlib.RegularLocalRing
import H4A3Euler
import H4EtalePoints

/-!
# 一点に集中する切断の局所計算

二重数への写像で正則パラメータを一つずつ検出する。
前のパラメータを落とした商でも同じ検出ができる。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology IsLocalRing
open H4.Generic H4.Generic.Cycles H4.Generic.Cycles.Product H4.Generic.Cycles.Diagonal
open H4.LM H4.LM.Bertini H4.Work.T04.Surface H4.Work.T06
namespace H4.Stacks433.EulerGeometry.LocalCut
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
local infixr:80 " ≫ₘ " => CategoryStruct.comp

section
variable {R : Type} [CommRing R] [IsLocalRing R] {I : Ideal R} {x : R}

/-- 既に切った座標が生成するイデアル I を法として独立なパラメータ。 -/
def Parameter (I : Ideal R) (x : R) : Prop :=
  x ∈ maximalIdeal R ∧ x ∉ I ⊔ maximalIdeal R ^ 2

theorem Parameter.notMem (h : Parameter I x) : x ∉ I :=
  fun hx => h.2 (Ideal.mem_sup_left hx)

theorem Parameter.regular [IsRegularLocalRing (R ⧸ I)] (h : Parameter I x) :
    IsRegularLocalRing (R ⧸ (I ⊔ Ideal.span {x})) := by
  let r := Ideal.Quotient.mk I
  have hm : (maximalIdeal R).map r = maximalIdeal (R ⧸ I) :=
    map_maximalIdeal_of_surjective r Ideal.Quotient.mk_surjective
  have hx : r x ∈ maximalIdeal (R ⧸ I) := hm ▸ Ideal.mem_map_of_mem r h.1
  have h2 : r x ∉ maximalIdeal (R ⧸ I)^2 := by
    rw [← hm,← Ideal.map_pow]
    intro ha
    apply h.2
    have z : x ∈ Ideal.comap r (Ideal.map r (maximalIdeal R ^ 2)) := ha
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      sup_comm] at z
    change x ∈ RingHom.ker (Ideal.Quotient.mk I) ⊔ maximalIdeal R ^ 2 at z
    rw [Ideal.mk_ker] at z
    exact z
  have : IsRegularLocalRing ((R ⧸ I) ⧸ Ideal.map r (Ideal.span {x})) := by
    rw [Ideal.map_span,Set.image_singleton]
    exact IsRegularLocalRing.quotient_span_singleton hx h2
  exact IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {x}))

theorem Parameter.detect {D : Type} [CommRing D] [IsLocalRing D] (f : R →+* D) [IsLocalHom f]
    (sq : maximalIdeal D ^ 2 = ⊥) (ker : I ≤ RingHom.ker f)
    (nz : f x ≠ 0) (m : f x ∈ maximalIdeal D) : Parameter I x := by
  refine ⟨?_, fun h => nz ?_⟩
  · rw [← maximalIdeal_comap f]
    exact m
  have le : (maximalIdeal R ^ 2).map f ≤ (⊥ : Ideal D) := by
    rw [Ideal.map_pow,← sq]
    have hle : (maximalIdeal R).map f ≤ maximalIdeal D :=
      Ideal.map_le_iff_le_comap.mpr (maximalIdeal_comap f).ge
    rw [pow_two,pow_two]
    exact Ideal.mul_mono hle hle
  exact (sup_le ker (Ideal.map_le_iff_le_comap.mp le)) h

end

#print axioms Parameter.regular
#print axioms Parameter.detect

section
variable {F : Type} [Field F]

theorem dual_zero {x : DualNumber F} : x ∈ maximalIdeal (DualNumber F) ↔ x.fst = 0 := by
  change ¬ IsUnit x ↔ _
  simp [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]

theorem dual_square : maximalIdeal (DualNumber F) ^ 2 = ⊥ := by
  rw [pow_two]
  refine bot_unique (Ideal.mul_le.mpr ?_)
  intro r hr s hs
  rw [dual_zero] at hr hs
  exact Ideal.mem_bot.mpr (TrivSqZeroExt.ext (by simp [hr]) (by simp [hr,hs]))

theorem dual_parameter {R : Type} [CommRing R] [IsLocalRing R] {I : Ideal R}
    (f : R →+* DualNumber F) [IsLocalHom f] (ker : I ≤ RingHom.ker f)
    {x : R} (eps : f x = DualNumber.eps) : Parameter I x := by
  apply Parameter.detect f dual_square ker
  · rw [eps]
    exact fun h => one_ne_zero (α := F) (congrArg TrivSqZeroExt.snd h)
  · rw [dual_zero,eps]
    rfl
end

#print axioms dual_parameter

end H4.Stacks433.EulerGeometry.LocalCut
end
