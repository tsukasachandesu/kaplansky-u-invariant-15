import H4Work10CoordinatesFinite

/-! # 分裂体を選んだ正方形の可換性を各辺の主因子の降下に帰着する -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.Truncated H4.LM.BaseChange H4.Orthogonal H4.Orthogonal.BigCell
namespace H4.Work.T10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace Family
open Kap15.LowFlag.Reduction
variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)

local instance noethStage : AlgebraicGeometry.IsNoetherian (model f) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (proj f)
  have := QuasiCompact.compactSpace_of_compactSpace (proj f)
  exact ⟨⟩

def across : splitModel (σ.comp f) ⟶ splitModel f :=
  (lift_square f σ).choose_spec.choose

theorem cycle_square (z : Z (model f)) :
    pullCycle (splitMap (σ.comp f)) (pullCycle (modelMap f σ rfl) z) =
      pullCycle (across f σ) (pullCycle (splitMap f) z) := by
  have hj := (lift_square f σ).choose_spec.choose_spec
  have : Flat (across f σ) := MorphismProperty.of_isPullback hj.2.1.flip
    (Gr.fpqc_field (lift_square f σ).choose).1.2
  have : Flat (modelMap f σ rfl) :=
    MorphismProperty.of_isPullback (model_square f σ rfl).flip (Gr.fpqc_field σ).1.2
  have : Flat (splitMap f) := (finite_cover (split_square f)).1
  have : Flat (splitMap (σ.comp f)) := (finite_cover (split_square (σ.comp f))).1
  exact (pull_square (across f σ) (splitMap f) (splitMap (σ.comp f))
    (modelMap f σ rfl) hj.2.2 z).symm

theorem chow_square (m : ℤ) (hg : OnPrincipal (modelMap f σ rfl) m)
    (hr : OnPrincipal (across f σ) m) (y : CH (model f) m) :
    finiteRestriction (σ.comp f) m (onChow _ m hg y) =
      onChow _ m hr (finiteRestriction f m y) := by
  obtain ⟨z,rfl⟩ := cl_surj m y
  exact congrArg (cl m) (cycle_square f σ z)

section
variable {X W : Scheme.{0}} [IsLocallyNoetherian X]
    [AlgebraicGeometry.IsNoetherian W] {K L : Type} [Field K] [Field L] [CharZero K]
    {q : X ⟶ Spec (.of K)} {π : W ⟶ Spec (.of L)} [LocallyOfFiniteType π]
    {p : W ⟶ X} {u : K →+* L} (pb : IsPullback p π q (Spec.map (CommRingCat.ofHom u)))

include pb

/-- 代数拡大の次数も、基底変換後の連結性も仮定しない。 -/
theorem principal_of_algebraic (hu : u.IsIntegral) (m : ℤ) : OnPrincipal p m := by
  let := u.toAlgebra
  have : Algebra.IsIntegral K L := ⟨hu⟩
  have : Flat p := MorphismProperty.of_isPullback pb.flip (Gr.fpqc_field u).1.2
  have : IsIntegralHom p := MorphismProperty.of_isPullback pb.flip
    (IsIntegralHom.SpecMap_iff.mpr hu)
  have : GeometricallyReduced p :=
    MorphismProperty.of_isPullback pb.flip (H4.Etale.reduced_algebraic K L)
  exact finitePrincipal p π m

theorem principal_of_finite (hu : u.Finite) (m : ℤ) : OnPrincipal p m :=
  principal_of_algebraic pb hu.to_isIntegral m

end

theorem base_principal (hσ : σ.Finite) (m : ℤ) : OnPrincipal (modelMap f σ rfl) m := by
  have := charZero_stage f
  exact principal_of_finite (model_square f σ rfl) hσ m

theorem across_principal (hσ : σ.Finite) (m : ℤ) : OnPrincipal (across f σ) m := by
  have := charZero_stage ((inclusion f).comp f)
  have hj := (lift_square f σ).choose_spec.choose_spec
  have fin : (inclusion (σ.comp f)).Finite := RingHom.finite_algebraMap.mpr inferInstance
  have hτ : (lift_square f σ).choose.Finite :=
    RingHom.Finite.of_comp_finite (f := inclusion f) (hj.1.symm ▸ fin.comp hσ)
  exact principal_of_finite hj.2.1 hτ m

theorem finite_square (hσ : σ.Finite) (m : ℤ) (z : CH (model f) m) :
    finiteRestriction (σ.comp f) m (onChow _ m (base_principal f σ hσ m) z) =
      onChow _ m (across_principal f σ hσ m) (finiteRestriction f m z) :=
  chow_square f σ m _ _ z

variable (terms : ∀ {L : Type} [Field L] (g : K₀ →+* L), Terms (proj g))
    (B : ∀ {L : Type} [Field L] (g : K₀ →+* L), IntegralBasis (splitModel g))

def finiteCoord (x : M₂ @terms f) : Kaplansky.Coeff :=
  coord @terms (fun {_} [_] k => splitModel k)
    (fun {_} [_] k => ordinary (B k)) (fun {_} [_] k => finiteRestriction k 8) f x

open H4.Generic.Cycles.Frame in
theorem finiteCoord_map
    {Q : Op (splitModel f)} {U : Op (splitModel (σ.comp f))}
    {a : CH (splitModel f) 0} {c : CH (splitModel (σ.comp f)) 0}
    (hb : normalized (B f) Q a) (hd : normalized (B (σ.comp f)) U c)
    (hg : OnPrincipal (modelMap f σ rfl) 0) (hr : OnPrincipal (across f σ) 0)
    (unit : onChow _ 0 hr a = c) (comm : ∀ i z, onChow _ 0 hr (Q i z) = U i (onChow _ 0 hr z))
    (x : M₂ @terms f) (y : M₂ @terms (σ.comp f))
    (hy : y.val = restrictAll (mod8 (onChow _ 0 hg)) x.val) :
    finiteCoord (σ.comp f) @terms @B y = finiteCoord f @terms @B x := by
  change decode (T09.after (ordinary (B (σ.comp f))) (finiteRestriction (σ.comp f) 8) y.val) =
    decode (T09.after (ordinary (B f)) (finiteRestriction f 8) x.val)
  rw [hy,finiteRestriction8,finiteRestriction8,
    T09.compare _ _ _ _ (mod8 (onChow _ 0 hg)) (mod8 (onChow _ 0 hr))
      (basis_map _ _ hb hd _ unit comm) (mod8_square _ _ _ _ (chow_square f σ 0 hg hr))]

#print axioms cycle_square
#print axioms chow_square
#print axioms finite_square
#print axioms finiteCoord_map
end Family
end H4.Work.T10
end
