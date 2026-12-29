import H4AffinePencil
import Determinant
import ConeCoordinates

/-! The affine coordinate ring depends on the isometry class of the quadratic part.
Use Kap15's linear parameterizations and its diagonalization of a hyperbolic plane. -/
noncomputable section
open MvPolynomial
namespace Kap15.H4Coordinates.Cuts.Pencil
variable {F : Type} [Field F] [CharZero F] {n : ℕ}
set_option maxHeartbeats 480000

def substitute (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval (Moving.Cone.vec (fun i => e (Pi.single i 1)) X)

omit [CharZero F] in
theorem substitute_eval (e : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (p : MvPolynomial (Fin n) F) (x : Fin n → F) :
    eval x (substitute e p) = eval (e x) p := by
  change aeval x (aeval (Moving.Cone.vec (fun i => e (Pi.single i 1)) X) p) = aeval (e x) p
  rw [comp_aeval_apply]
  congr 2
  change aeval (R := F) x ∘ Moving.Cone.vec (fun i => e (Pi.single i 1)) X = e x
  rw [Moving.Cone.vec_map,show aeval (R := F) x ∘ (X : Fin n → MvPolynomial (Fin n) F) = x by ext; simp]
  have hs : ∑ i, x i • (Pi.single i 1 : Fin n → F) = x := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  funext i
  have h := congrFun (congrArg e hs) i
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simpa only [Moving.Cone.vec,smul_eq_mul,mul_comm (x _)] using h

def variableEquiv (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    MvPolynomial (Fin n) F ≃ₐ[F] MvPolynomial (Fin n) F := by
  refine AlgEquiv.ofAlgHom (substitute e) (substitute e.symm) ?_ ?_
  all_goals
    apply AlgHom.ext
    intro p
    apply MvPolynomial.funext
    intro x
    simp only [AlgHom.comp_apply,substitute_eval,LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply,AlgHom.id_apply]

def modelOfIsometry (c : F) {b d : Fin n → F} (e : (Diag b).IsometryEquiv (Diag d)) :
    Model c b ≃ₐ[F] Model c d := by
  refine Ideal.quotientEquivAlg _ _ (variableEquiv e.symm.toLinearEquiv) ?_
  rw [Ideal.map_span,Set.image_singleton]
  have he : substitute e.symm.toLinearEquiv (quad c b) = quad c d := by
    apply MvPolynomial.funext
    intro x
    rw [substitute_eval]
    have h := e.symm.map_app x
    simp only [Diag,QuadraticMap.weightedSumSquares_apply,smul_eq_mul,← pow_two] at h
    simp only [quad,map_add,map_sum,map_mul,map_pow,eval_C,eval_X]
    exact congrArg (c + ·) h
  exact congrArg (fun a => Ideal.span {a}) he.symm

theorem split_form {b : Fin (n+3) → F} (hb : ∀ i, b i ≠ 0)
    (hi : ∃ x : Fin (n+3) → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    ∃ d : Fin (n+3) → F, (∀ i, d i ≠ 0) ∧ d (Fin.succ 0) = -d 0 ∧
      Nonempty ((Diag b).IsometryEquiv (Diag d)) := by
  let := invertibleOfNonzero (two_ne_zero (α := F))
  obtain ⟨r,hr,⟨e⟩⟩ := split_diagonal hb hi
  refine ⟨prefixPlane r,?_,by simp [prefixPlane],⟨e.trans (pairIso r).symm⟩⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [prefixPlane]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp [prefixPlane]
    · simpa [prefixPlane] using hr k

#print axioms modelOfIsometry
#print axioms split_form
end Kap15.H4Coordinates.Cuts.Pencil
end
