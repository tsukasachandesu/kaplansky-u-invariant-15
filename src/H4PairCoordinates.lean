import H4HyperbolicFiber

/-! Change a diagonal pair r, -r into the product r T Y. -/
noncomputable section
open MvPolynomial
namespace Kap15.H4Coordinates.Cuts.Hyperbolic
open Kap15.H4Coordinates.Cuts.Pencil
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [CharZero F] {n : ℕ}

abbrev P (F : Type) [Field F] (n : ℕ) := MvPolynomial (Fin (n+2)) F

def pair : Fin (n+2) → P F n :=
  Fin.cons (α := fun _ => P F n) (C (2 : F)⁻¹ * (X 0 + X (Fin.succ 0)))
    (Fin.cons (α := fun _ => P F n) (C (2 : F)⁻¹ * (X 0 - X (Fin.succ 0)))
      (fun i => X i.succ.succ))

def unpair : Fin (n+2) → P F n :=
  Fin.cons (α := fun _ => P F n) (X 0 + X (Fin.succ 0))
    (Fin.cons (α := fun _ => P F n) (X 0 - X (Fin.succ 0))
      (fun i => X i.succ.succ))

private theorem half : C ((2 : F)⁻¹) * 2 = (1 : P F n) := by
  simpa only [map_mul,map_ofNat,map_one] using congrArg (C : F →+* P F n) (inv_mul_cancel₀ (two_ne_zero (α := F)))

def pairEquiv : P F n ≃ₐ[F] P F n := by
  refine AlgEquiv.ofAlgHom (aeval pair) (aeval unpair) ?_ ?_
  all_goals
    ext i : 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [AlgHom.comp_apply, aeval_X,pair,unpair,Fin.cons_zero,Fin.cons_succ,
        map_add,map_mul,aeval_C,algebraMap_eq,AlgHom.id_apply]
      linear_combination X (0 : Fin (n+2)) * (half (F := F) (n := n))
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp only [AlgHom.comp_apply,aeval_X,pair,unpair,Fin.cons_zero,Fin.cons_succ,
          map_sub,map_mul,aeval_C,algebraMap_eq,AlgHom.id_apply]
        linear_combination X (Fin.succ (0 : Fin (n+1))) * (half (F := F) (n := n))
      · simp [pair,unpair]

def paired (c : F) (b : Fin (n+2) → F) : P F n :=
  C (b 0) * X 0 * X (Fin.succ 0) +
    (C c + ∑ i : Fin n, C (b i.succ.succ) * X i.succ.succ ^ 2)

theorem pair_equation (c : F) (b : Fin (n+2) → F) (h : b (Fin.succ 0) = -b 0) :
    pairEquiv (quad c b) = paired c b := by
  change aeval (R := F) pair (quad c b) = _
  rw [quad,Fin.sum_univ_succ,Fin.sum_univ_succ,h]
  simp only [paired,map_add,map_sum,map_mul,map_pow,map_neg,aeval_C,aeval_X,algebraMap_eq,
    pair,Fin.cons_succ,Fin.cons_zero]
  have he : (C ((2 : F)⁻¹) * 2 : P F n) ^ 2 = 1 := by rw [half,one_pow]
  linear_combination C (b 0) * X (0 : Fin (n+2)) * X (Fin.succ 0) * he

def decompose (c : F) (b : Fin (n+2) → F) (h : b (Fin.succ 0) = -b 0) :
    Model c b ≃ₐ[F] Slice (Polynomial.C (b 0) * Polynomial.X) (Polynomial.C c)
      (fun i : Fin n => Polynomial.C (b i.succ.succ)) := by
  let e := (renameEquiv F (_root_.finSuccEquiv (n+1))).trans (optionEquivRight F (Fin (n+1)))
  refine Ideal.quotientEquivAlg _ _ (pairEquiv.trans e) ?_
  rw [Ideal.map_span,Set.image_singleton]
  change _ = Ideal.span {e (pairEquiv (quad c b))}
  rw [pair_equation c b h]
  simp [e,paired,relation, show _root_.finSuccEquiv (n+1) 1 = some 0 by
    rw [← Fin.succ_zero_eq_one]; simp only [finSuccEquiv_succ]]

#print axioms decompose
end Kap15.H4Coordinates.Cuts.Hyperbolic
end
