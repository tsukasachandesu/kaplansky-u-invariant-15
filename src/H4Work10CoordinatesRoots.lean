import H4SplitDiagonal
import QuadSteps

/-! # 16 個の平方根が生成する有限分裂体と体拡大 -/
noncomputable section
open Kap15 H4.Orthogonal H4.Orthogonal.BigCell
namespace H4.Work.T10.Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {F E : Type} [Field F] [Field E] (f : K₀ →+* F)

def weight (i : Option (Fin 15)) : F := i.elim (-1) (Kap15.coeff f)

def root (i : Option (Fin 15)) : AlgebraicClosure F :=
  (IsAlgClosed.exists_eq_mul_self (algebraMap F (AlgebraicClosure F) (weight f i))).choose

theorem root_sq (i : Option (Fin 15)) :
    root f i ^ 2 = algebraMap F (AlgebraicClosure F) (weight f i) := by
  rw [sq]
  exact (IsAlgClosed.exists_eq_mul_self _).choose_spec.symm

def fieldOfRoots : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.adjoin F (Set.range (root f))

instance finite_roots : FiniteDimensional F (fieldOfRoots f) := by
  let : Finite (Set.range (root f)) := (Set.finite_range _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)

theorem mem_root (i : Option (Fin 15)) : root f i ∈ fieldOfRoots f :=
  IntermediateField.subset_adjoin F _ (Set.mem_range_self i)

abbrev inclusion := algebraMap F (fieldOfRoots f)

theorem split_frame :
    Nonempty (Frame (Diag ((inclusion f) ∘ Kap15.coeff f)) 5) := by
  have := charZero_stage f
  let r (i) : fieldOfRoots f := ⟨root f i,mem_root f i⟩
  have h (i) : r i ^ 2 = inclusion f (weight f i) := by
    apply Subtype.ext
    exact root_sq f i
  have ne (i : Fin 15) : inclusion f (Kap15.coeff f i) ≠ 0 :=
    fun h0 => Kap15.coeff_ne f i ((inclusion f).injective (h0.trans (map_zero _).symm))
  have h1 : r none ^ 2 = -1 := by
    rw [h,show weight f none = -1 from rfl,map_neg,map_one]
  exact frame_of_roots (m:=5) (inclusion f ∘ Kap15.coeff f) ne
    (fun i => r (some i)) (fun i => h (some i)) (r none) h1

/-- 平方根の符号が違っても拡大先の選んだ有限体に入る。 -/
theorem lift_field (σ : F →+* E) :
    ∃ τ : fieldOfRoots f →+* fieldOfRoots (σ.comp f),
      τ.comp (inclusion f) = (inclusion (σ.comp f)).comp σ := by
  let : Algebra F E := σ.toAlgebra
  let ψ : AlgebraicClosure F →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift
  let W := (fieldOfRoots (σ.comp f)).restrictScalars F
  have sub : fieldOfRoots f ≤ W.comap ψ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change ψ (root f i) ∈ fieldOfRoots (σ.comp f)
    have e : ψ (root f i) ^ 2 = root (σ.comp f) i ^ 2 := by
      rw [← map_pow,root_sq,root_sq,ψ.commutes]
      rw [IsScalarTower.algebraMap_apply F E (AlgebraicClosure E)]
      change algebraMap E (AlgebraicClosure E) (σ (weight f i)) = _
      cases i with
      | none => simp [weight]
      | some i => rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with a|a
    · rw [a]; exact mem_root _ _
    · rw [a]; exact neg_mem (mem_root _ _)
  let τ : fieldOfRoots f →+* fieldOfRoots (σ.comp f) :=
    (ψ.toRingHom.comp (fieldOfRoots f).subtype).codRestrict
      (fieldOfRoots (σ.comp f)) (fun x => sub x.property)
  refine ⟨τ,?_⟩
  apply RingHom.ext
  intro x
  apply Subtype.ext
  exact (ψ.commutes x).trans (IsScalarTower.algebraMap_apply F E (AlgebraicClosure E) x)

#print axioms split_frame
#print axioms lift_field
end H4.Work.T10.Family
end
