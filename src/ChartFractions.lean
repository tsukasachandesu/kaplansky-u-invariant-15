import ChartPoint
import PolynomialStep
import SqueezeRank

/-! Fraction generation by the coordinate filtration. -/
noncomputable section
namespace Kap15.Hilbert
open Submodule MvPolynomial Kap15.Hilbert.Graded
open scoped Pointwise

def Generates {F E : Type} [Field F] [Field E] [Algebra F E] (V : Submodule F E) : Prop :=
  ∀ x : E, ∃ (k : ℕ) (u v : E), u ∈ V^k ∧ v ∈ V^k ∧ v ≠ 0 ∧ x * v = u

variable {F : Type} [Field F] {m : ℕ}
variable {a : Fin (m+3) → F}
  [Fact (∀ r : ChartFrac F m, r ^ 2 ≠ radicand a + 0*r)]

theorem polynomial_mem (p : ChartPoly F m) :
    ∃ k : ℕ, inclusion a p ∈ space F (standard a)^k := by
  obtain ⟨k,hk⟩ := polynomial_cover p
  have h : (pieces F (Finset.univ : Finset (Fin (m+1)))).map (inclusion a).toLinearMap ≤
      space F (standard a) := by
    rw [← standard_base, space_split (standard_last a)]
    exact le_sup_right
  refine ⟨k, pow_incl h k ?_⟩
  rw [← Submodule.map_pow]
  exact ⟨p,hk,rfl⟩

theorem standard_generates : Generates (space F (standard a)) := by
  let V := space F (standard a)
  let R := ChartPoly F m
  let K := ChartFrac F m
  let Q := Chart a
  have hg : Monotone fun n : ℕ => V^n := power_grows (space_one (standard_last a))
  intro x
  obtain ⟨D,U,W,hU,hW⟩ := clear_denominators_fin (R := R) (L := K)
    (fun _ : Fin 1 => x.re) (fun _ : Fin 1 => x.im)
  let d := inclusion a D.val
  have hd : d ≠ 0 := fun h => nonZeroDivisors.ne_zero D.property (inc_inj (h.trans (map_zero _).symm))
  have hr : algebraMap R K D.val * x.re = algebraMap R K (U 0) := by
    rw [hU 0, IsLocalization.mk'_spec' K (U 0) D]
  have hi : algebraMap R K D.val * x.im = algebraMap R K (W 0) := by
    rw [hW 0, IsLocalization.mk'_spec' K (W 0) D]
  have he : x * d = inclusion a (U 0) + QuadraticAlgebra.omega * inclusion a (W 0) := by
    change x * (algebraMap K Q (algebraMap R K D.val)) =
      algebraMap K Q (algebraMap R K (U 0)) + QuadraticAlgebra.omega * algebraMap K Q (algebraMap R K (W 0))
    rw [mul_comm]
    apply QuadraticAlgebra.ext
    · change (algebraMap R K D.val) * x.re + radicand a * 0 * x.im =
        algebraMap R K (U 0) + (0 * algebraMap R K (W 0) + radicand a * 1 * 0)
      rw [hr]
      ring
    · change (algebraMap R K D.val) * x.im + 0 * x.re + 0 * 0 * x.im =
        0 + (0 * 0 + 1 * algebraMap R K (W 0) + 0 * 1 * 0)
      rw [hi]
      ring
  obtain ⟨i,hu⟩ := polynomial_mem (a := a) (U 0)
  obtain ⟨j,hw⟩ := polynomial_mem (a := a) (W 0)
  obtain ⟨l,hd'⟩ := polynomial_mem (a := a) D.val
  have homega : (QuadraticAlgebra.omega : Chart a) ∈ V := by
    rw [← standard_root a]
    exact space_mem _ _
  have hh : (QuadraticAlgebra.omega : Chart a) * inclusion a (W 0) ∈ V^(j+1) := by
    rw [pow_succ']
    exact mul_mem_mul homega hw
  exact ⟨i+(j+1)+l, _, d, add_mem (hg (show i ≤ i+(j+1)+l by omega) hu)
    (hg (show j+1 ≤ i+(j+1)+l by omega) hh), hg (by omega : l ≤ i+(j+1)+l) hd', hd, he⟩

end Kap15.Hilbert
end
