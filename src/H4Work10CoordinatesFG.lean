import H4Work10CoordinatesRegular
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.Localization.BaseChange

/-! # 標数零の任意の体拡大に対する整数 Chow 群の制限
超越基底で純超越拡大と代数拡大に分ける。後者の次数には制限を置かない。
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Kap15
open H4.Generic.IncidenceChart H4.Generic.Cycles H4.Generic.Cycles.Product
open H4.LM H4.LM.BaseChange
open scoped TensorProduct nonZeroDivisors
namespace H4.Work.T10.Family
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

theorem rational_tensor (K E ι : Type) [Field K] [Field E] [Algebra K E] :
    IsDomain (E ⊗[K] FractionRing (MvPolynomial ι K)) := by
  let A := MvPolynomial ι K
  let i : A →ₐ[K] E ⊗[K] A := Algebra.TensorProduct.includeRight
  let S := A⁰.map i
  have hi : Function.Injective i :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K E).injective
  have : IsDomain (E ⊗[K] A) :=
    (MvPolynomial.algebraTensorAlgEquiv (σ:=ι) K E).toRingEquiv.isDomain_iff.mpr inferInstance
  have hS : S ≤ (E ⊗[K] A)⁰ := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff i hi).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hx))
  have : IsDomain (Localization S) := IsLocalization.isDomain_localization hS
  exact (IsLocalization.tensorProductEquivOfMapIncludeRight K E A⁰
    (FractionRing A) (Localization S)).toRingEquiv.isDomain_iff.mpr inferInstance

section
variable {X W : Scheme.{0}} [IsLocallyNoetherian X]
    [AlgebraicGeometry.IsNoetherian W] {K L : Type} [Field K] [Field L] [CharZero K]
    {q : X ⟶ Spec (.of K)} [LocallyOfFiniteType q] [QuasiCompact q]
    {π : W ⟶ Spec (.of L)} [LocallyOfFiniteType π]
    {p : W ⟶ X} {u : K →+* L} (pb : IsPullback p π q (Spec.map (CommRingCat.ofHom u)))
include pb

theorem principal_of_field (m : ℤ) : OnPrincipal p m := by
  let := u.toAlgebra
  obtain ⟨ι,x,hx⟩ := exists_isTranscendenceBasis' K L
  let T := IntermediateField.adjoin K (Set.range x)
  have : Algebra.IsAlgebraic T L := hx.isAlgebraic_field
  refine principal_of_tower pb (algebraMap K T) (algebraMap T L)
    (IsScalarTower.algebraMap_eq K T L).symm ?_ (algebraMap_isIntegral_iff.mpr inferInstance) m
  apply Kap15.H4Coordinates.spec_geometricallyIntegral
  intro E _ _
  have := rational_tensor K E ι
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[K] E)
    hx.1.aevalEquivField).toRingEquiv.isDomain_iff.mp inferInstance

theorem principal_of_fg (_hu : u.EssFiniteType) (m : ℤ) : OnPrincipal p m :=
  principal_of_field pb m

end

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F) (σ : F →+* E)

attribute [local instance] noethStage

theorem base_field (m : ℤ) : OnPrincipal (modelMap f σ rfl) m := by
  have := charZero_stage f
  exact principal_of_field (model_square f σ rfl) m

theorem across_field (m : ℤ) : OnPrincipal (across f σ) m := by
  have := charZero_stage ((inclusion f).comp f)
  exact principal_of_field (lift_square f σ).choose_spec.choose_spec.2.1 m

def baseRes (m : ℤ) : CH (model f) m →+ CH (model (σ.comp f)) m :=
  onChow _ m (base_field f σ m)

def splitRes (m : ℤ) : CH (splitModel f) m →+ CH (splitModel (σ.comp f)) m :=
  onChow _ m (across_field f σ m)

theorem field_square (m : ℤ) (z : CH (model f) m) :
    restriction (σ.comp f) m (baseRes f σ m z) =
      splitRes f σ m (restriction f m z) :=
  chow_square f σ m (base_field f σ m) (across_field f σ m) z

theorem base_fg (_hσ : σ.EssFiniteType) (m : ℤ) : OnPrincipal (modelMap f σ rfl) m :=
  base_field f σ m

theorem across_fg (_hσ : σ.EssFiniteType) (m : ℤ) : OnPrincipal (across f σ) m :=
  across_field f σ m

theorem fg_square (hσ : σ.EssFiniteType) (m : ℤ) (z : CH (model f) m) :
    finiteRestriction (σ.comp f) m (onChow _ m (base_fg f σ hσ m) z) =
      onChow _ m (across_fg f σ hσ m) (finiteRestriction f m z) :=
  field_square f σ m z

open Kap15.LowFlag

/-- 各段は多項式環の分数体とその二次拡大からなる。 -/
theorem chart_fg {n : ℕ} (b : Fin (n+3) → F) :
    (algebraMap F (Chart b)).EssFiniteType := by
  have : Algebra.EssFiniteType (ChartPoly F n) (ChartFrac F n) :=
    Algebra.EssFiniteType.of_isLocalization (ChartFrac F n) (ChartPoly F n)⁰
  have := Algebra.EssFiniteType.comp F (ChartPoly F n) (ChartFrac F n)
  rw [RingHom.essFiniteType_algebraMap]
  exact Algebra.EssFiniteType.comp F (ChartFrac F n) (Chart b)

variable {V W : Scheme.{0}} {v : V ⟶ Spec (.of F)} {w : W ⟶ Spec (.of E)}
    {ds : List ℕ} {r : Two V →+ Two W}

theorem along_fg (h : Along σ ds v w r) : σ.EssFiniteType := by
  induction h with
  | @nil K _ _ _ => exact (RingHom.FiniteType.of_surjective _ (Function.surjective_id)).essFiniteType
  | @cons K L _ _ n b hb _ A B u z _ d q es s tail ih => exact (chart_fg b).comp ih

theorem along_square (h : Along σ ds v w r) (m : ℤ) (z : CH (model f) m) :
    finiteRestriction (σ.comp f) m (onChow _ m (base_fg f σ (along_fg σ h) m) z) =
      onChow _ m (across_fg f σ (along_fg σ h) m) (finiteRestriction f m z) :=
  fg_square f σ (along_fg σ h) m z

#print axioms along_square
#print axioms principal_of_field
#print axioms field_square
#print axioms rational_tensor
#print axioms principal_of_fg
#print axioms fg_square
end H4.Work.T10.Family
end
