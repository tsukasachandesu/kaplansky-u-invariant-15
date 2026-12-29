import H4Work10CoordinatesChange
import H4LowCover

/-! # 正則拡大の後に任意の代数拡大をした場合の主因子の降下 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.BaseChange
namespace H4.Work.T10.Family
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

/-- 中間体上では主因子一つ、代数拡大後は主因子の有限和を取る。
    体拡大自体が局所有限表示であることは仮定しない。 -/
theorem principal_of_tower {X W : Scheme.{0}} [IsLocallyNoetherian X]
    [AlgebraicGeometry.IsNoetherian W] {K T L : Type} [Field K] [Field T] [Field L]
    [CharZero K] {q : X ⟶ Spec (.of K)} [LocallyOfFiniteType q] [QuasiCompact q]
    {π : W ⟶ Spec (.of L)} [LocallyOfFiniteType π]
    {p : W ⟶ X} {u : K →+* L} (pb : IsPullback p π q (Spec.map (CommRingCat.ofHom u)))
    (a : K →+* T) (b : T →+* L) (e : b.comp a = u)
    (reg : GeometricallyIntegral (Spec.map (CommRingCat.ofHom a))) (alg : b.IsIntegral)
    (m : ℤ) : OnPrincipal p m := by
  let A := Spec.map (CommRingCat.ofHom a)
  let B := Spec.map (CommRingCat.ofHom b)
  have ba : B ≫ₛ A = Spec.map (CommRingCat.ofHom u) := by
    unfold B A
    rw [← Spec.map_comp,← e]
    rfl
  let r := pullback.fst q A
  let s := pullback.snd q A
  have right : IsPullback r s q A := IsPullback.of_hasPullback q A
  let j : W ⟶ pullback q A := pullback.lift p (π ≫ₛ B) (by rw [Category.assoc,ba]; exact pb.w)
  have jr : j ≫ₛ r = p := pullback.lift_fst _ _ _
  have js : j ≫ₛ s = π ≫ₛ B := pullback.lift_snd _ _ _
  have left : IsPullback j π s B := IsPullback.of_right (by rw [jr,ba]; exact pb) js right
  have : LocallyOfFiniteType s := MorphismProperty.of_isPullback right inferInstance
  have : QuasiCompact s := MorphismProperty.of_isPullback right inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := QuasiCompact.compactSpace_of_compactSpace s
  have : AlgebraicGeometry.IsNoetherian (pullback q A) := ⟨⟩
  have : Flat r := MorphismProperty.of_isPullback right.flip (Gr.fpqc_field a).1.2
  have : GeometricallyIntegral r := MorphismProperty.of_isPullback right.flip reg
  have : Flat j := MorphismProperty.of_isPullback left.flip (Gr.fpqc_field b).1.2
  have : CharZero T := charZero_of_injective_ringHom a.injective
  intro z hz
  rw [← jr,← pull_comp]
  exact principal_of_algebraic left alg m _ (Flag.principal_of_geometricallyIntegral r z hz)

#print axioms principal_of_tower
end H4.Work.T10.Family
end
