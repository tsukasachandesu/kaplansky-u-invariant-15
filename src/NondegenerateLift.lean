import QuadIndex

/-! The coordinate lift from ChartOfCoords only needs a nonzero coefficient
in the penultimate slot. Include the elementary reflection from NormalizePoint
so this also applies after an earlier base change has made the form isotropic. -/
namespace Kap15.Place
open MvPolynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {m : ℕ} {a : Fin (m+3) → F}

theorem lift_nondegenerate (ha : ∀ i, a i ≠ 0)
    [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand a + 0*r)]
    (z : Fin (m+3) → L) (hl : z (Fin.last (m+2)) = 1)
    (hz : ∑ i, algebraMap F L (a i) * z i ^ 2 = 0)
    (hi : Function.Injective (MvPolynomial.aeval (R := F) (fun i : Fin (m+1) => z i.castSucc.castSucc))) :
    ∃ p : Chart a →ₐ[F] L, (∀ i : Fin (m+1), p (algebraMap (ChartFrac F m) (Chart a)
      (algebraMap (ChartPoly F m) (ChartFrac F m) (MvPolynomial.X i))) = z i.castSucc.castSucc) ∧
      p (QuadraticAlgebra.omega : Chart a) = z (Fin.castSucc (Fin.last (m+1))) := by
  let j := Fin.castSucc (Fin.last (m+1))
  let g : ChartFrac F m →ₐ[F] L := IsFractionRing.liftAlgHom hi
  have hx (i : Fin (m+1)) :
      g (algebraMap (ChartPoly F m) (ChartFrac F m) (X i)) = z i.castSucc.castSucc := by
    rw [show g = IsFractionRing.liftAlgHom hi by rfl, IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X _ _
  have hn : algebraMap F L (a j) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F L).injective).mpr (ha j)
  have he : z j ^ 2 = g (radicand a) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,hl,one_pow,mul_one] at hz
    simp only [radicand,map_mul,map_sum,map_add,map_pow,map_neg,map_inv₀,hx,AlgHom.commutes]
    change z j ^ 2 = - (algebraMap F L (a j))⁻¹ * _
    field_simp
    linear_combination hz
  let : Algebra (ChartFrac F m) L := g.toAlgebra
  let : IsScalarTower F (ChartFrac F m) L :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have he' : z j * z j = radicand a • (1 : L) + (0 : ChartFrac F m) • z j := by
    rw [zero_smul,add_zero,Algebra.smul_def,mul_one,←sq]
    exact he
  let w : {u : L // u * u = radicand a • (1 : L) + (0 : ChartFrac F m) • u} := ⟨z j,he'⟩
  let q : Chart a →ₐ[ChartFrac F m] L := QuadraticAlgebra.lift w
  refine ⟨q.restrictScalars F,?_,?_⟩
  · intro i
    exact (q.commutes _).trans (hx i)
  · exact congrArg Subtype.val (QuadraticAlgebra.lift.symm_apply_apply w)

theorem center_exists {n : ℕ} (c : Fin n → L) (hc : ∀ i, c i ≠ 0)
    (h₂ : (2 : L) ≠ 0) (h : ¬ Aniso c) (j : Fin n) :
    ∃ y : Fin n → L, y j ≠ 0 ∧ (∑ k, c k * y k ^ 2) = 0 := by
  unfold Aniso at h
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  by_cases hj : x j = 0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx'
    change x i ≠ 0 at hi
    have hij : i ≠ j := by rintro rfl;exact hi hj
    let d := c i + c j
    let e := 2 * c i * x i
    let y (k : Fin n) := d * x k - (if k = i then e else 0) - (if k = j then e else 0)
    have he : e ≠ 0 := mul_ne_zero (mul_ne_zero h₂ (hc i)) hi
    refine ⟨y,by simp [y,hij.symm,hj,he],?_⟩
    have eq (k : Fin n) : c k * y k ^ 2 = d^2 * (c k * x k ^ 2) +
        (if k = j then c j * e^2 else 0) - (if k = i then c j * e^2 else 0) := by
      by_cases hki : k = i
      · subst k
        simp [y,hij,d,e]
        ring
      by_cases hkj : k = j
      · subst k
        simp [y,hij.symm,hj]
      simp [y,hki,hkj]
      ring
    simp_rw [eq]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hx]
    simp
  exact ⟨x,hj,hx⟩

variable {m : ℕ} {a : Fin (m+3) → F}

end Kap15.Place
