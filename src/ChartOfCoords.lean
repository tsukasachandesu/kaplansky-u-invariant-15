import QuadIndex

/-!
# The chart field at a generic point

Algebraic independence of the first coordinates determines the map on
the rational function field. The equation of the quadric then sends
the distinguished quadratic root to the penultimate coordinate.
-/

namespace Kap15.Hilbert
open MvPolynomial
variable {F L : Type} [Field F] [Field L] [Algebra F L]
variable {m : ℕ} {a : Fin (m+3) → F}

theorem chart_of_coords (ha : Aniso a)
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
    (map_ne_zero_iff _ (algebraMap F L).injective).mpr (anisotropic_coeff_ne_zero a ha j)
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

end Kap15.Hilbert
