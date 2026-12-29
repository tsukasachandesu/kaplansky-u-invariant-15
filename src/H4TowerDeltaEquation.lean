import H4TowerDeltaPlane

/-! # 五変数の制限式と任意の局所環への特殊化 -/
noncomputable section
open Kap15 QuadraticMap Kap15.PfTenKNWittSplitting
namespace H4.Stacks433.TowerDelta
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {F K : Type} [Field F] [Field K]


abbrev Inclusion (K : Type) [Field K] := (K × (Fin 4 → K)) →ₗ[K] (Fin 16 → K)
variable (a : Fin 16 → K) (j : Inclusion K)

def column : Fin 5 → Fin 16 → K :=
  Fin.snoc (fun i : Fin 4 => j (0, Pi.single i 1)) (j (1,0))

theorem coordinates (x : Fin 5 → K) :
    ∑ k : Fin 5, x k • column j k =
      j (x (Fin.last 4),fun i : Fin 4 => x i.castSucc) := by
  rw [Fin.sum_univ_castSucc]
  simp only [column,Fin.snoc_last,Fin.snoc_castSucc,← map_smul,← map_sum,← map_add]
  congr 1
  apply Prod.ext
  · simp [Prod.fst_sum]
  · funext i
    simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply, mul_ite]

open MvPolynomial

def cutForm : MvPolynomial (Fin 5) K :=
  ∑ i, C (a i) * (∑ k, X k * C (column j k i)) ^ 2

theorem cutForm_eq [Infinite K] {c : K}
    (he : ∀ t u, Diag a (j (t,u)) = c * t^2) :
    cutForm a j = C c * X (Fin.last 4) ^ 2 := by
  apply MvPolynomial.funext
  intro x
  have h := he (x (Fin.last 4)) (fun i : Fin 4 => x i.castSucc)
  rw [← coordinates j x] at h
  simpa [cutForm,Diag,weightedSumSquares_apply,Finset.sum_apply,pow_two] using h

theorem cut_local [Infinite K] {c : K}
    (he : ∀ t u, Diag a (j (t,u)) = c * t^2)
    {R : Type} [CommRing R] (p : K →+* R) (x : Fin 5 → R) :
    (∑ i, p (a i) * (∑ k, x k * p (column j k i)) ^ 2) = p c * x (Fin.last 4) ^ 2 := by
  have hh : ∀ k, eval₂Hom p x (X k) = x k := fun k => eval₂_X _ _ _
  simpa only [cutForm,map_sum,map_mul,map_pow,eval₂Hom_C,hh] using
    congrArg (eval₂Hom p x) (cutForm_eq a j he)

#print axioms coordinates
#print axioms cutForm_eq
#print axioms cut_local
end H4.Stacks433.TowerDelta
end
