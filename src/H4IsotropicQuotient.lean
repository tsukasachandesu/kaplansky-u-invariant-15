import H4SplitDiagonal
import Mathlib.RingTheory.Flat.Equalizer

/-! The transported universal quotient remains isotropic. Use exactness of
tensoring over a field to recover its kernel, then quadratic baseChange_ext. -/
noncomputable section
open Module TensorProduct AlgebraTensorModule Kap15
namespace H4.Orthogonal.BigCell
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
variable {F K L : Type} [Field F] [Field K] [Field L] {n r : ℕ}

section Tower
variable [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

private theorem coordinates (x : K ⊗[F] Vec F n) :
    piScalarRight F L L (Fin n) (cancelBaseChange F K L L (Vec F n) (1 ⊗ₜ[K] x)) =
      algebraMap K L ∘ piScalarRight F K K (Fin n) x := by
  ext j
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [tmul_add,map_add,map_add,Pi.add_apply,hx,hy]
    simp
  | tmul a v =>
    simp [Algebra.smul_def,← IsScalarTower.algebraMap_apply F K L]

private theorem kernel_iso (a : Fin n → F) (N : Submodule K (K ⊗[F] Vec F n))
    (h : ∀ x ∈ N, Diag (algebraMap F K ∘ a) (piScalarRight F K K (Fin n) x) = 0)
    (y : L ⊗[F] Vec F n) (hy : Grassmannian.baseChangeMkQ L N y = 0) :
    Diag (algebraMap F L ∘ a) (piScalarRight F L L (Fin n) y) = 0 := by
  let E := cancelBaseChange F K L L (Vec F n)
  let T := (piScalarRight F L L (Fin n)).toLinearMap.comp
    (E.toLinearMap.comp (N.subtype.baseChange L))
  let Q := Diag (algebraMap F L ∘ a)
  have hv : Q.comp T = 0 := by
    refine baseChange_ext (R:=K) (A:=L) (M₂:=↥N) (N₁:=L) (Q₁:=Q.comp T) (Q₂:=0) ?_
    intro x
    change Diag (algebraMap F L ∘ a)
      (piScalarRight F L L (Fin n) (E (1 ⊗ₜ[K] (x : K ⊗[F] Vec F n)))) = 0
    have e : algebraMap F L ∘ a = algebraMap K L ∘ (algebraMap F K ∘ a) :=
      funext fun _ => IsScalarTower.algebraMap_apply _ K _ _
    rw [coordinates,e,extend_diag,h x x.property,map_zero]
  have hmem : E.symm y ∈ LinearMap.ker (AlgebraTensorModule.lTensor L L N.mkQ) := hy
  rw [Module.Flat.ker_lTensor_eq,Submodule.ker_mkQ] at hmem
  obtain ⟨t,ht⟩ := hmem
  have he : E (N.subtype.baseChange L t) = y := E.eq_symm_apply.mp ht
  have hz : Q (T t) = 0 := DFunLike.congr_fun hv t
  change Q (piScalarRight F L L (Fin n) (E (N.subtype.baseChange L t))) = 0 at hz
  rwa [he] at hz

end Tower

def inCoordinates (ρ : F →+* K) (a : Fin n → F)
    (P : letI := ρ.toAlgebra; Grassmannian K (K ⊗[F] Vec F n) r) : Prop :=
  letI := ρ.toAlgebra
  ∀ x ∈ P.toSubmodule, Diag (ρ ∘ a) (piScalarRight F K K (Fin n) x) = 0

def liftQuotient (ρ : F →+* K) (i : K →+* L)
    (P : letI := ρ.toAlgebra; Grassmannian K (K ⊗[F] Vec F n) r) :
    Grassmannian L (Vec L n) r :=
  letI := ρ.toAlgebra
  letI := (i.comp ρ).toAlgebra
  let f : K →ₐ[F] L := ⟨i,fun _ => rfl⟩
  (piScalarRight F L L (Fin n)).moveGrass (Grassmannian.map f P)

theorem liftQuotient_isotropic (ρ : F →+* K) (i : K →+* L) (a : Fin n → F)
    (P : letI := ρ.toAlgebra; Grassmannian K (K ⊗[F] Vec F n) r)
    (h : inCoordinates ρ a P) :
    ∀ x ∈ (liftQuotient ρ i P).toSubmodule, Diag (i.comp ρ ∘ a) x = 0 := by
  let := ρ.toAlgebra
  let := (i.comp ρ).toAlgebra
  let f : K →ₐ[F] L := ⟨i,fun _ => rfl⟩
  let := f.toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  rintro _ ⟨t,ht,rfl⟩
  exact kernel_iso a P.toSubmodule h t ht

#print axioms liftQuotient_isotropic
end H4.Orthogonal.BigCell
end
