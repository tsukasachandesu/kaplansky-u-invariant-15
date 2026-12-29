import LineDegree
import FirstLoss

/-!
# The degree of a restricted pencil

The coordinate bounds are calculated over the purely transcendental
extension, so the quadratic form is still anisotropic there. These
bounds survive the move to the generic line, where the form becomes
isotropic. Pairing with V detects the degree of U+wV.
-/

namespace Kap15.Line
open Polynomial Subform
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {a : Fin 15 → F}

theorem twice_le (ha : Aniso a) (V : Fin 15 → Poly14 F) (i : Fin 15) :
    2 * (V i).totalDegree ≤ (normPoly a V).totalDegree := by
  let K := Rat14 F
  let d := fun j : Fin 14 => algebraMap (Poly14 F) K (MvPolynomial.X j)
  have hd : AlgebraicIndependent F d := (MvPolynomial.algebraicIndependent_X (Fin 14) F).map'
    (f := IsScalarTower.toAlgHom F (Poly14 F) K) (IsFractionRing.injective _ _)
  have hq : ∀ x, Q (fun j => algebraMap F K (a j)) x = 0 → x = 0 :=
    anisotropic_fractionRing_mvPolynomial 14 a ha
  rw [←degree_restrict 0 d hd,←degree_restrict 0 d hd (normPoly a V)]
  unfold normPoly
  simp only [map_sum,map_mul,map_pow,restrict_C]
  exact degree_of_Q hq (fun j => restrict F 0 d (V j)) i

theorem restrict_bound {x d : Fin 14 → L} (ha : Aniso a) (hd : AlgebraicIndependent F d)
    (V : Fin 15 → Poly14 F) (i : Fin 15) :
    2 * (restrict F x d (V i)).natDegree ≤
      (Q (fun j => C (algebraMap F L (a j))) (fun j => restrict F x d (V j))).natDegree := by
  have he : Q (fun j => C (algebraMap F L (a j))) (fun j => restrict F x d (V j)) =
      restrict F x d (normPoly a V) := by
    simp only [Q,normPoly,map_sum,map_mul,map_pow,restrict_C]
  rw [he,degree_restrict x d hd,degree_restrict x d hd]
  exact twice_le ha V i

noncomputable def ht {K : Type} [Field K] (V : Fin 15 → K[X]) := Finset.univ.sup fun i => (V i).natDegree

theorem ht_le {U : Fin 15 → L[X]} {n : ℕ} (h : ∀ i, (U i).natDegree ≤ n) : ht U ≤ n :=
  Finset.sup_le fun i _ => h i

theorem le_ht (U : Fin 15 → L[X]) (i : Fin 15) : (U i).natDegree ≤ ht U :=
  Finset.le_sup (f := fun j => (U j).natDegree) (Finset.mem_univ i)

theorem ht_norm {A : Fin 15 → L} {V : Fin 15 → L[X]}
    (hv : ∀ i, 2 * (V i).natDegree ≤ (Q (fun j => C (A j)) V).natDegree) :
    (Q (fun j => C (A j)) V).natDegree = 2 * ht V := by
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (le_ht V i)))
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 15)).Nonempty) (fun j => (V j).natDegree)
  rw [ht,hi];exact hv i

theorem ht_pair (A : Fin 15 → L) (U V : Fin 15 → L[X]) :
    (B (fun j => C (A j)) U V).natDegree ≤ ht U + ht V := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans (le_ht U i)) (le_ht V i))

theorem ht_solution {A : Fin 15 → L} {U V : Fin 15 → L[X]} {w : L[X]}
    (hw : w.natDegree = 1)
    (hu : ∀ i, 2 * (U i).natDegree ≤ (Q (fun j => C (A j)) U).natDegree)
    (hv : ∀ i, 2 * (V i).natDegree ≤ (Q (fun j => C (A j)) V).natDegree)
    (hn : Q (fun j => C (A j)) V ≠ 0)
    (he : Q (fun j => C (A j)) U = -(w^2) * Q (fun j => C (A j)) V)
    (ho : B (fun j => C (A j)) U V = 0) :
    ht (fun i => U i + w * V i) = ht V + 1 := by
  let P := fun i => U i + w * V i
  have hw₀ : w ≠ 0 := fun h => by simp [h] at hw
  have hu' := ht_norm hu
  rw [he,natDegree_mul (neg_ne_zero.mpr (pow_ne_zero _ hw₀)) hn,natDegree_neg,
    natDegree_pow,hw,ht_norm hv] at hu'
  have hp : B (fun j => C (A j)) V P = w * Q (fun j => C (A j)) V := by
    simpa [Bself,show B (fun j => C (A j)) V U = 0 from (Bsym _ _ _).trans ho,
      sub_eq_add_neg] using! Bline (fun j => C (A j)) V U V 1 (-w)
  have hl := ht_pair A V P
  rw [hp,natDegree_mul hw₀ hn,hw,ht_norm hv] at hl
  apply le_antisymm
  · apply ht_le
    intro i
    apply natDegree_add_le_of_degree_le
    · have := le_ht U i
      omega
    exact natDegree_mul_le.trans (by have := le_ht V i;omega)
  change ht V + 1 ≤ ht P
  omega

end Kap15.Line
