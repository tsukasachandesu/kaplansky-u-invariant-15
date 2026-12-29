import H4Eq10Axes
import Mathlib.Algebra.MvPolynomial.Funext

/-! # 座標変換の二次関係を多項式恒等式として任意の環へ移す -/
noncomputable section
open Kap15 H4.Stacks433.TowerDelta
namespace H4.Stacks433.Eq10
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
variable {k R S : Type} [Field k] [CommRing R] [CommRing S]
open MvPolynomial QuadraticMap
variable {μ ν : Type} [Fintype μ] [DecidableEq μ]

def change (u : k →+* R) (A : (μ → k) ≃ₗ[k] (ν → k)) (x : μ → R) (j : ν) : R :=
  ∑ i, u (A (Pi.single i 1) j) * x i

theorem change_base (u : k →+* R) (A : (μ → k) ≃ₗ[k] (ν → k)) (x : μ → k) :
    change u A (u ∘ x) = u ∘ A x := by
  have e : x = ∑ i, x i • Pi.single i (1 : k) := by
    ext i; simp [Finset.sum_apply,Pi.single_apply]
  funext j
  conv => rhs; rw [e]
  simp only [change,Function.comp_apply,map_sum,Finset.sum_apply,map_smul,
    Pi.smul_apply,smul_eq_mul,map_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem change_map (u : k →+* R) (A : (μ → k) ≃ₗ[k] (ν → k)) (x : μ → R)
    (f : R →+* S) :
    f ∘ change u A x = change (f.comp u) A (f ∘ x) := by
  funext j
  simp only [change,Function.comp_apply,map_sum,map_mul,RingHom.comp_apply]

theorem change_mul (u : k →+* R) (A : (μ → k) ≃ₗ[k] (ν → k)) (x : μ → R) (t : R)
    (j : ν) : change u A (fun i => t * x i) j = t * change u A x j := by
  rw [change,change,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem undo [Infinite k] [Fintype ν] [DecidableEq ν] (u : k →+* R)
    (A : (μ → k) ≃ₗ[k] (ν → k)) (x : μ → R) :
    change u A.symm (change u A x) = x := by
  have e : change C A.symm (change C A X) = (X : μ → MvPolynomial μ k) := by
    funext j
    apply MvPolynomial.funext
    intro v
    have ev : eval v ∘ (X : μ → MvPolynomial μ k) = (RingHom.id k) ∘ v := funext fun _ => eval_X _
    have ec : (eval v).comp (C : k →+* MvPolynomial μ k) = RingHom.id k := by ext; simp
    have w := change_map C A.symm (change C A X) (eval v)
    rw [ec,change_map C A X,ec,ev,change_base,change_base,A.symm_apply_apply] at w
    exact (congrFun w j).trans (eval_X _).symm
  have w := change_map C A.symm (change C A X) (eval₂Hom u x)
  rw [e,eval₂Hom_comp_C,change_map] at w
  simpa only [eval₂Hom_comp_C,Function.comp_def,eval₂Hom_X'] using w.symm

theorem change_quad [Infinite k] (u : k →+* R)
    (A : (Fin 16 → k) ≃ₗ[k] (Axis → k)) (d : Fin 8 → k) (s : Fin 16 → k)
    (h : ∀ v, quad d (A v) = Diag s v) (x : Fin 16 → R) :
    quad (u ∘ d) (change u A x) = ∑ i, u (s i) * x i ^ 2 := by
  have e : quad (C ∘ d) (change C A X) =
      (∑ i, C (s i) * X i ^ 2 : MvPolynomial (Fin 16) k) := by
    apply MvPolynomial.funext
    intro v
    have ev : eval v ∘ (X : Fin 16 → MvPolynomial (Fin 16) k) = (RingHom.id k) ∘ v :=
      funext fun _ => eval_X _
    have ec : (eval v).comp (C : k →+* MvPolynomial (Fin 16) k) = RingHom.id k := by ext; simp
    rw [quad_map,change_map,ec,ev,change_base]
    simpa only [Function.comp_def,RingHom.id_apply,eval_C,map_sum,map_mul,map_pow,eval_X,
      Diag,weightedSumSquares_apply,smul_eq_mul,pow_two] using! h v
  have hz := congrArg (eval₂Hom u x) e
  rw [quad_map,change_map,eval₂Hom_comp_C] at hz
  simpa only [Function.comp_def,eval₂Hom_C,eval₂Hom_X',map_sum,map_mul,map_pow] using hz

#print axioms undo
#print axioms change_quad
end H4.Stacks433.Eq10
end
