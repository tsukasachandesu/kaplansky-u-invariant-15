import SmallPlanes
import ThreeFlags
import CurveSpringer

/-! An anisotropic form with a single hyperbolic plane has Witt index one. -/

namespace Kap15
open QuadraticMap PfTenKNWittSplitting
variable {F : Type} [Field F] {n : ℕ}

def NoPlane (a : Fin n → F) : Prop :=
  ∀ (x y : Fin n → F), LinearIndependent F ![x,y] →
    (∑ i, a i * x i ^ 2) = 0 → (∑ i, a i * y i ^ 2) = 0 →
    (∑ i, a i * x i * y i) = 0 → False

theorem plane_proportional {c : Fin n → F} (hc : Aniso c)
    {x y : (Fin n → F) × F × F} (hy : y ≠ 0)
    (hq : ∀ s t : F, addPlane (Diag c) (s • x + t • y) = 0) : ∃ d : F, d • y = x := by
  have an (v : Fin n → F) (h : Diag c v = 0) : v = 0 := by
    apply hc
    simpa only [Diag, weightedSumSquares_apply, smul_eq_mul, _root_.sq] using h
  have cross (s t : F) (z : (Fin n → F) × F × F)
      (hz : z = s • x + t • y) (hr : z.2.1 = 0) :
      z.1 = 0 ∧ y.2.1 * z.2.2 = 0 := by
    have h : Diag c z.1 + z.2.1 * z.2.2 = 0 := hz.symm ▸ hq s t
    rw [hr, zero_mul,add_zero] at h
    have hw := an _ h
    have hw' : Diag c y.1 + y.2.1 * y.2.2 = 0 := by
      change addPlane (Diag c) y = 0
      simpa only [zero_smul,zero_add,one_smul] using hq 0 1
    have hd : addPlane (Diag c) (z+y) = 0 := by
      rw [hz,add_assoc,show t • y + y = (t+1) • y by rw [add_smul, one_smul]]
      exact hq _ _
    change Diag c (z.1 + y.1) + (z.2.1 + y.2.1) * (z.2.2 + y.2.2) = 0 at hd
    rw [hw, hr, zero_add, zero_add] at hd
    exact ⟨hw, by linear_combination hd - hw'⟩
  by_cases h : y.2.1 = 0
  · have hfirst := (cross 0 1 y (by simp) h).1
    have hlast : y.2.2 ≠ 0 := by
      intro hl
      exact hy (Prod.ext hfirst (Prod.ext h hl))
    have hx : Diag c x.1 + x.2.1 * x.2.2 = 0 := by
      change addPlane (Diag c) x = 0
      simpa only [zero_smul,add_zero,one_smul] using hq 1 0
    have hxy : addPlane (Diag c) (x+y) = 0 := by simpa only [one_smul] using hq 1 1
    change Diag c (x.1+y.1) + (x.2.1+y.2.1) * (x.2.2+y.2.2) = 0 at hxy
    rw [hfirst,h,add_zero,add_zero] at hxy
    have hx1 : x.2.1 = 0 := (mul_eq_zero.mp (show x.2.1 * y.2.2 = 0 by
      linear_combination hxy - hx)).resolve_right hlast
    have hx0 := (cross 1 0 x (by simp) hx1).1
    refine ⟨x.2.2/y.2.2,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change _ • y.1 = x.1
      rw [hfirst,hx0,smul_zero]
    · change _ * y.2.1 = x.2.1
      rw [h,hx1,mul_zero]
    · exact div_mul_cancel₀ _ hlast
  · let d := x.2.1 / y.2.1
    let z := x - d • y
    have hr : z.2.1 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ h).symm
    obtain ⟨hz,hl⟩ := cross 1 (-d) z (by simp [z,sub_eq_add_neg]) hr
    have hzero : z = 0 := Prod.ext hz (Prod.ext hr ((mul_eq_zero.mp hl).resolve_left h))
    exact ⟨d,(sub_eq_zero.mp hzero).symm⟩

theorem SplitsOne.no_plane {a : Fin (n+3) → F} {c : Fin (n+1) → F}
    (h : SplitsOne (n := n) a c) (hc : Aniso c) : NoPlane a := by
  obtain ⟨e⟩ := h
  intro x y hli hx hy hxy
  obtain ⟨yne,notmul⟩ := linearIndependent_fin2.mp hli
  have ey : e y ≠ 0 := fun h => yne (e.injective (h.trans (map_zero e).symm))
  have hz (s t : F) : addPlane (Diag c) (s • e x + t • e y) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, e.map_app]
    simp only [Diag, weightedSumSquares_apply, smul_eq_mul, Pi.add_apply,Pi.smul_apply]
    calc
      _ = s^2*(∑ i, a i*x i^2) + t^2*(∑ i, a i*y i^2) +
          2*s*t*(∑ i, a i*x i*y i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hx,hy,hxy]; ring
  obtain ⟨d,hd⟩ := plane_proportional hc ey hz
  exact notmul d (e.injective ((map_smul e d y).trans hd))

end Kap15
