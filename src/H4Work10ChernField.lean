import H4Work10ChernBranches
import H4Work10CoordinatesFG
import H4FlagFlatChern

/-! # 任意の標数零体拡大と第一 Chern 作用の交換
超越基底で分けて、前半は既約な逆像、後半は全ての枝の和を取る。 -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15 Topology
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM (Z QuasiProjective)
open H4.LM.BaseChange H4.Work.T04
namespace H4.Work.T10
local infixr:80 " ≫ₛ " => CategoryStruct.comp
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

section
variable {X W : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian W] (p : W ⟶ X)

theorem regular_cuts [Flat p] [GeometricallyIntegral p] : PreservesCut p := by
  intro M z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single x n =>
    have e : pullCycle p (Finsupp.single x n) = Finsupp.single (Flag.liftPoint p x) n := by
      rw [Flag.pull_eq]
      exact Finsupp.mapDomain_single
    rw [cut_single,map_zsmul,flat_frame,e,cut_single]

theorem cut_cl {k : Type} [Field k] [Infinite k] {q : X ⟶ Spec (.of k)} [LocallyOfFiniteType q]
    (b : QuasiProjective q) (M : Frames X) (m : ℤ) (z : Z X) :
    first M m b (cl m z) = cl m (cutCycle M z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single x n => rw [cl_single,map_zsmul,first_prime,cut_single,map_zsmul]; rfl

theorem cut_natural {k K : Type} [Field k] [Field K] [Infinite k] [Infinite K]
    {q : X ⟶ Spec (.of k)} [LocallyOfFiniteType q] {v : W ⟶ Spec (.of K)} [LocallyOfFiniteType v]
    (b : QuasiProjective q) (a : QuasiProjective v) (hp : PreservesCut p)
    (M : Frames X) (m : ℤ) (d : OnPrincipal p m) (z : CH X m) :
    onChow p m d (first M m b z) = first (M.pull p) m a (onChow p m d z) := by
  obtain ⟨c,rfl⟩ := cl_surj m z
  have on (w : Z X) : onChow p m d (cl m w) = cl m (pullCycle p w) := rfl
  rw [cut_cl,on,on,cut_cl,hp M]
end

namespace Family

theorem cuts_of_tower {X W : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian W] {K T L : Type} [Field K] [Field T] [Field L]
    [CharZero K] {q : X ⟶ Spec (.of K)} [LocallyOfFiniteType q] [QuasiCompact q]
    {π : W ⟶ Spec (.of L)} [LocallyOfFiniteType π]
    {p : W ⟶ X} {u : K →+* L} (pb : IsPullback p π q (Spec.map (CommRingCat.ofHom u)))
    (a : K →+* T) (b : T →+* L) (e : b.comp a = u)
    (reg : GeometricallyIntegral (Spec.map (CommRingCat.ofHom a))) (alg : b.IsIntegral)
    : PreservesCut p := by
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
  let := b.toAlgebra
  have : Algebra.IsIntegral T L := ⟨alg⟩
  have : IsIntegralHom j := MorphismProperty.of_isPullback left.flip
    (IsIntegralHom.SpecMap_iff.mpr alg)
  have : GeometricallyReduced j :=
    MorphismProperty.of_isPullback left.flip (H4.Etale.reduced_algebraic T L)
  rw [← jr]
  intro M z
  rw [← pull_comp,regular_cuts r M,algebraic_cuts j π (M.pull r),pull_comp]
  rfl

section
variable {X W : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian W] {K L : Type} [Field K] [Field L] [CharZero K]
    {q : X ⟶ Spec (.of K)} [LocallyOfFiniteType q] [QuasiCompact q]
    {π : W ⟶ Spec (.of L)} [LocallyOfFiniteType π]
    {p : W ⟶ X} {u : K →+* L} (pb : IsPullback p π q (Spec.map (CommRingCat.ofHom u)))
include pb

theorem field_cuts : PreservesCut p := by
  let := u.toAlgebra
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' K L
  let T := IntermediateField.adjoin K (Set.range x)
  have : Algebra.IsAlgebraic T L := hx.isAlgebraic_field
  refine cuts_of_tower pb (algebraMap K T) (algebraMap T L)
    (IsScalarTower.algebraMap_eq K T L).symm ?_ (algebraMap_isIntegral_iff.mpr inferInstance)
  apply Kap15.H4Coordinates.spec_geometricallyIntegral
  intro E _ _
  have := rational_tensor K E ι
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[K] E)
    hx.1.aevalEquivField).toRingEquiv.isDomain_iff.mp inferInstance

theorem field_first [Infinite L] (b : QuasiProjective q) (a : QuasiProjective π)
    (M : Frames X) (m : ℤ) (z : CH X m) :
    onChow p m (principal_of_field pb m) (first M m b z) =
      first (M.pull p) m a (onChow p m (principal_of_field pb m) z) :=
  cut_natural p b a (field_cuts pb) M m _ z
end

#print axioms field_cuts
#print axioms field_first
end Family
end H4.Work.T10
end
