import ConeCoordinates

/-! Coordinate linear sections. -/
noncomputable section
namespace Kap15.Moving.Cone
open MvPolynomial
variable {F σ : Type} [Field F] {n : ℕ}

def omitX (F : Type) [Field F] (i : Fin (n+1)) :
    MvPolynomial (Fin (n+1)) F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval (i.insertNth (α := fun _ => MvPolynomial (Fin n) F) 0 X)

@[simp] theorem omit_self (i : Fin (n+1)) : omitX F i (X i) = 0 := by simp [omitX]

@[simp] theorem omit_other (i : Fin (n+1)) (j : Fin n) :
    omitX F i (X (i.succAbove j)) = X j := by simp [omitX]

theorem omit_surjective (i : Fin (n+1)) : Function.Surjective (omitX F i) := by
  have e : (omitX F i).comp (rename i.succAbove) = AlgHom.id F _ := by
    ext j
    simp
  exact fun p => ⟨rename i.succAbove p,DFunLike.congr_fun e p⟩

theorem omit_kernel (i : Fin (n+1)) (p : MvPolynomial (Fin (n+1)) F) :
    omitX F i p = 0 ↔ X i ∣ p := by
  let q := quot (X i : MvPolynomial (Fin (n+1)) F)
  have e : q = (q.comp (rename i.succAbove)).comp (omitX F i) := by
    ext j
    induction j using Fin.succAboveCases i <;> simp [q]
  constructor
  · intro h
    apply (eq_zero _ _).mp
    change q p = 0
    rw [e,AlgHom.comp_apply,h,map_zero]
  · rintro ⟨u,rfl⟩
    rw [map_mul,omit_self,zero_mul]

variable [Fintype σ] [DecidableEq σ] (w : Fin (n+1) → σ → F) (a : σ → F) (i : Fin (n+1))

theorem omit_vec :
    omitX F i ∘ vec w X = vec (w ∘ i.succAbove) X := by
  rw [vec_map]
  funext k
  rw [vec,Fin.sum_univ_succAbove _ i]
  simp [vec]

theorem omit_eq : omitX F i (equation w a) = equation (w ∘ i.succAbove) a := by
  rw [equation,diagonal_map,omit_vec,equation]

def project : RingOf (equation w a) →ₐ[F] RingOf (equation (w ∘ i.succAbove) a) :=
  res (omitX F i) (omit_eq w a i)

theorem project_point :
    project w a i ∘ point w a = point (w ∘ i.succAbove) a := by
  have h (u : Fin (n+1) → σ → F) :
      point u a = quot (equation u a) ∘ vec u X := (vec_map _ _ _).symm
  rw [h,← Function.comp_assoc]
  have he : project w a i ∘ quot (equation w a) =
      quot (equation (w ∘ i.succAbove) a) ∘ omitX F i := rfl
  rw [he,Function.comp_assoc,omit_vec,vec_map,point]

theorem project_surj : Function.Surjective (project w a i) :=
  res_surj (omit_eq w a i) (omit_surjective i)

theorem project_kernel :
    ∀ z, project w a i z = 0 ↔ quot (equation w a) (X i) ∣ z :=
  res_kernel (omit_eq w a i) (omit_surjective i) (omit_kernel i)

theorem project_regular (h : equation (w ∘ i.succAbove) a ≠ 0) :
    Function.Injective (fun z => quot (equation w a) (X i) * z) := by
  apply regular_var
  rw [← omit_kernel,omit_eq]
  exact h

#print axioms project_regular
end Kap15.Moving.Cone
end

